"""Fixed-ratio transport of probability states (Corollary 2)."""
import numpy as np
from scipy.integrate import solve_ivp


def radial(xs, z, state, lam, counts, *, reduced=True):
    """Return full states at successive x values, including the supplied start.

    The initial state must be the probability solution at (xs[0], z*xs[0]).
    Decreasing grids can be severely unstable. Prefer radial_grid for queries.
    reduced=False integrates all 3k components for comparison.
    """
    xs, lam, counts, state = [np.asarray(v, float) for v in (xs, lam, counts, state)]
    k = lam.size
    if (lam.shape != (k,) or k < 2 or counts.shape != (k,) or
            state.shape != (3*k,) or xs.ndim != 1 or xs.size < 2 or
            not all(np.isfinite(v).all() for v in (xs, lam, counts, state)) or
            np.any(xs <= 0) or np.any(lam <= 0) or np.any(np.diff(lam) <= 0) or
            np.any(counts < 1) or np.any(counts != np.floor(counts)) or
            not lam[0] < z < lam[-1] or z in lam or
            not (np.all(np.diff(xs) > 0) or np.all(np.diff(xs) < 0))):
        raise ValueError("Require a monotone positive grid and a regular interior ray")
    x0 = xs[0]
    if reduced:
        a = counts/2
        power = a.sum()-1
        t0 = state[1:k+1]
        m0 = state[2*k+1:]
        m = np.r_[m0, (z-lam[:-1]) @ m0/(lam[-1]-z)]
        forcing = (1-z/lam)*m
        b0 = t0.sum()/x0
        def scale(x):
            return np.exp(power*np.log(x/x0)-(x-x0)/2)

        def rhs(x, u):
            s = u[1:]
            factor = scale(x)
            c = (lam @ s)/(z*x)
            return np.r_[b0*factor+z*c, forcing*factor+(z/lam)*(a*c-s/2)]

        start = np.r_[state[0], state[k+1:2*k+1]]
    else:
        from hgm.moment_system import derivative

        def rhs(x, u):
            dx, dy = derivative(x, z*x, u, lam, counts)
            return np.asarray(dx)+z*np.asarray(dy)

        start = state

    sol = solve_ivp(rhs, (x0, xs[-1]), start, t_eval=xs, method="DOP853",
                    rtol=1e-11, atol=1e-13)
    if not sol.success:
        raise RuntimeError(sol.message)
    if not reduced:
        return sol.y.T
    factor = scale(xs)[:, None]
    return np.column_stack((sol.y[0], (xs/x0)[:, None]*factor*t0,
                            sol.y[1:].T, factor*m0))


def radial_grid(xs, z, lam, counts):
    """Initialize at the smallest x, propagate forward and restore request order."""
    from hgm.fourier_init import initialize

    xs = np.asarray(xs, float)
    if xs.ndim != 1 or not xs.size:
        raise ValueError("Expected a nonempty vector of thresholds")
    grid, indices = np.unique(xs, return_inverse=True)
    seed = initialize(grid[0], z*grid[0], lam, counts, order=64, step=.10)
    values = seed[None, :] if grid.size == 1 else radial(grid, z, seed, lam, counts)
    return values[indices]
