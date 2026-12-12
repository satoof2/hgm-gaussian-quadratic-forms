"""Fixed-y extensions. All Gaussian coordinates are independent N(0,1)."""
from math import cos, sin, sqrt, exp, pi, erf
import numpy as np
from scipy.special import gammainc, roots_legendre
from scipy.integrate import solve_ivp
from hgm.bivariate import integral, polar

nodes, weights = roots_legendre(24)


def vector_polar(xs, y):
    """Gauss-Legendre baseline for the original model at positive thresholds."""
    a = np.arctan2(np.sqrt(np.maximum(y-xs, 0)), np.sqrt(np.maximum(3*xs-y, 0)))
    width = (pi/2-a)/2
    t = a[:, None] + width[:, None]*(nodes+1)
    vals = -np.expm1(-y/(2+4*np.sin(t)**2))
    return 2/pi*(-a*np.expm1(-xs/2)+width*np.sum(vals*weights, axis=1))


def repeated(xs, y):
    """A=I3, B=diag(1,3,3). Set x=y/3+t^2."""
    xs = np.asarray(xs, float)
    if y <= 0:
        return np.zeros_like(xs)
    a = y/3
    out = gammainc(1.5, np.maximum(xs, 0)/2)
    mask = xs > a
    if mask.any():
        def rhs(t, state):
            _, p, q = state
            return (2*t*(p-sqrt(1.5)*t*q), t*(1/(a+t*t)-1)*p, -t*q)

        q = exp(-a/2)/sqrt(2*pi)
        t = np.sqrt(np.minimum(xs[mask], y)-a)
        sol = solve_ivp(rhs, (0, max(t)), [gammainc(1.5,a/2), sqrt(a)*q,q],
                        dense_output=True, method='DOP853', rtol=1e-11, atol=1e-13)
        if not sol.success:
            raise RuntimeError(sol.message)
        out[mask] = sol.sol(t)[0]
    return out


def diagonal(x, y, k):
    """B=diag(1,k,3), k=2 or 3. Condition on the middle coordinate."""
    if min(x,y) <= 0:
        return 0.
    stop = sqrt(min(x,y/k))
    cuts = {0., stop}
    for slope in (1,3):
        if slope != k:
            cuts.add(sqrt(np.clip((y-slope*x)/(k-slope), 0, stop**2)))
    cuts = sorted(cuts)
    return sum(integral(lambda z: sqrt(2/pi)*exp(-z*z/2)*polar(x-z*z,y-k*z*z),
                        a,b) for a,b in zip(cuts,cuts[1:]))


def noncommuting(x,y):
    """A=diag(1,2), B=[[1.5,-sqrt(3)/2],[-sqrt(3)/2,2.5]]."""
    if min(x,y) <= 0:
        return 0.
    def f(t):
        a = 1+sin(t)**2
        b = 1+2*sin(t-pi/6)**2
        return -np.expm1(-min(x/a,y/b)/2)
    # Split at the zeros of w'(xB-yA)w using its eigenvectors.
    d, v = np.linalg.eigh([[1.5*x-y,-sqrt(3)*x/2],[-sqrt(3)*x/2,2.5*x-2*y]])
    cuts = [0., pi]
    if d[0] < 0 < d[1]:
        for sign in (-1,1):
            u = v @ [sqrt(d[1]), sign*sqrt(-d[0])]
            cuts.append(np.arctan2(u[1],u[0]) % pi)
    cuts.sort()
    return sum(integral(f,a,b) for a,b in zip(cuts,cuts[1:]))/pi


def slices(x,y):
    """Independent check by intersecting intervals for Z2 given Z1."""
    if min(x,y) <= 0:
        return 0.
    stop = sqrt(min(x,y/1.2))
    def f(z):
        r = sqrt(max(0,(x-z*z)/2))
        h = sqrt(max(0,(y-1.2*z*z)/2.5))
        c = sqrt(3)*z/5
        lo, hi = max(-r,c-h), min(r,c+h)
        return exp(-z*z/2)/sqrt(2*pi)*max(0,erf(hi/sqrt(2))-erf(lo/sqrt(2)))
    # At a crossing, u=Z1^2 satisfies (1.25*x+.25*u-y)^2=1.5*u*(x-u).
    b = 1.25*x-y
    cuts = [0., stop]
    for root in np.roots([1.5625, .5*b-1.5*x, b*b]):
        if np.isreal(root) and 0 < root.real < stop**2:
            cuts.append(sqrt(root.real))
    cuts.sort()
    return sum(integral(f,a,b) for a,b in zip(cuts,cuts[1:]))


def distinct(x,y):
    """B=diag(1,2,3). Condition on Z1, then integrate the remaining angle."""
    if min(x,y) <= 0:
        return 0.
    stop = sqrt(min(x,y))
    def f(z):
        r, s = x-z*z, y-z*z
        a = np.arctan2(sqrt(max(0,s-2*r)),sqrt(max(0,3*r-s)))
        tail = integral(lambda t: -np.expm1(-s/(4+2*sin(t)**2)),a,pi/2)
        return sqrt(2/pi)*exp(-z*z/2)*2/pi*(-a*np.expm1(-r/2)+tail)
    cuts = sorted({0.,stop,*(sqrt(np.clip((k*x-y)/(k-1),0,stop**2)) for k in (2,3))})
    return sum(integral(f,a,b) for a,b in zip(cuts,cuts[1:]))


def rotated_sweep(xs, y):
    """HGM for the noncommuting example after whitening A."""
    xs = np.asarray(xs, float)
    if y <= 0:
        return np.zeros_like(xs)
    inv = np.diag([1., 1/sqrt(2)])
    B = np.array([[1.5,-sqrt(3)/2],[-sqrt(3)/2,2.5]])
    (m,M), V = np.linalg.eigh(inv @ B @ inv)
    H = V.T @ inv @ inv @ V
    h = np.trace(H)/2
    d = (H[0,0]-H[1,1])/2
    r = np.hypot(d,H[0,1])
    phase = np.arctan2(H[0,1],d)
    K = 1/(2*pi*sqrt(2))
    out = np.zeros_like(xs)
    for i in np.flatnonzero((xs > 0) & (xs <= y/M)):
        out[i] = noncommuting(xs[i],y)
    if np.any(xs >= y/m):
        out[xs >= y/m] = noncommuting(y/m,y)
    mid = (xs > y/M) & (xs < y/m)
    if not mid.any():
        return out

    def rhs(t, state):
        _, u, z, ep, em = state
        x = y/(m+(M-m)*cos(t)**2)
        dx = x*x*(M-m)*sin(2*t)/y
        p, n = pi-2*t-phase, -pi+2*t-phase
        second = u+(2*z-sin(p)*ep+sin(n)*em)/(x*r)
        return (dx*u, -dx*(h*u+r*z)/2-ep-em,
                -dx*(h*z+r*second)/2-cos(p)*ep-cos(n)*em,
                -ep*(dx*(h+r*cos(p))/2+x*r*sin(p)),
                -em*(dx*(h+r*cos(n))/2-x*r*sin(n)))

    a = y/M
    def moment(k):
        return K*integral(lambda s: cos(2*s-phase)**k *
                          exp(-a*(h+r*cos(2*s-phase))/2), -pi/2, pi/2)
    e = K*exp(-a*H[1,1]/2)
    init = [noncommuting(a,y),moment(0),moment(1),e,e]
    t = np.arccos(np.sqrt(np.clip((y/xs[mid]-m)/(M-m),0,1)))
    sol = solve_ivp(rhs,(0,pi/2),init,method='DOP853',dense_output=True,
                    rtol=1e-11,atol=1e-13)
    if not sol.success:
        raise RuntimeError(sol.message)
    out[mid] = sol.sol(t)[0]
    return out
