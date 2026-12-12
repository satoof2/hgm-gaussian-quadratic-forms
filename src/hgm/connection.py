"""Local fixed-x connection across one interior knot of the moment system."""
import numpy as np
from numpy.polynomial.legendre import legvander
from scipy.special import roots_legendre
from scipy.stats import chi2


def _joint(x, offset, gaps, counts, step):
    """Reconstruct M only. Keep the signed normal coordinate separate."""
    span = gaps[-1]-gaps[0]
    delta = (offset[:, None]-gaps)/span
    a = counts/2
    t = np.exp(np.arange(-36., 36.-np.log(np.min(abs(delta))), step))
    b = 1+1j*t[:, None, None]*delta
    phi = np.exp(-np.sum(a*np.log(b), axis=2))
    value = np.sum(t[:, None, None]*(phi[:, :, None]/b).real, axis=0)
    return chi2.pdf(x, sum(counts))*step*a*value/(np.pi*span)


def _integration(order):
    """Integration from 0 to each mapped Gauss node and to 1."""
    v, w = roots_legendre(order)
    basis = legvander(v, order)
    primitive = np.empty((order, order))
    primitive[:, 0] = (1+v)/2
    primitive[:, 1:] = (basis[:, 2:]-basis[:, :-2])/2
    return (1+v)/2, w/2, (primitive @ basis[:, :-1].T)*(w/2)


def connect(x, y0, y1, state, lam, counts, *, order=20, step=.16):
    """Transport F,T,S and reconstruct M for a narrow crossing at fixed x.

    Requires endpoints strictly inside adjacent sectors. Raises on nonconvergence.
    """
    lam, counts = np.asarray(lam, float), np.asarray(counts, float)
    k = len(lam)
    state = np.asarray(state, float)
    if (k < 3 or counts.shape != (k,) or state.shape != (3*k,) or
            not np.all(np.isfinite(np.r_[x,y0,y1,lam,counts,state])) or
            x <= 0 or lam[0] <= 0 or np.any(np.diff(lam) <= 0) or
            np.any(counts < 1) or np.any(counts != np.floor(counts)) or
            not 0 < step <= 1 or not 4 <= order <= 128):
        raise ValueError("Invalid state, spectrum or integration parameters")
    z0, z1 = y0/x, y1/x
    i, j = sorted(np.searchsorted(lam,[z0,z1]))
    if not (0 < i and j == i+1 and j < k and z0 not in lam and z1 not in lam):
        raise ValueError("Expected adjacent open sectors")
    knot = lam[i]
    gaps = lam-knot
    u0, u1 = z0-knot, z1-knot
    q, weights, integral = _integration(order)
    F, T, S = state[0], state[1:k+1].copy(), state[k+1:2*k+1].copy()
    # Approach the knot from the source, then leave it on the target side.
    for u, direction in ((u0,-1),(u1,1)):
        v = q if direction == 1 else 1-q
        offset = u*v**4
        dy = 4*x*u*direction*v**3
        M = _joint(x, offset, gaps, counts, step)
        y = x*(knot+offset)
        values = np.broadcast_to(S, M.shape)
        for _ in range(40):
            fy = (values @ lam)/y
            rhs = dy[:,None]*((fy[:,None]*counts-values)/2-M)/lam
            updated = S+integral @ rhs
            if np.max(abs(updated-values)) < 2e-15:
                break
            values = updated
        else:
            raise ArithmeticError("Local iteration failed. Move endpoints closer to knot.")
        F += weights @ (dy*fy)
        T += (weights*dy) @ M
        S += weights @ rhs
    end = _joint(x, np.array([u1]), gaps, counts, step)[0]
    return np.r_[F,T,S,end[:-1]]
