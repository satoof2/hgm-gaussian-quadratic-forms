"""A=I3 and positive B with three distinct eigenvalues."""
from math import exp, expm1, pi, sqrt, atan2, sin
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.special import gammainc


def sweep(xs, y, eigenvalues, cutoff=34.):
    a, b, c = sorted(map(float, eigenvalues))
    if not 0 < a < b < c or not np.isfinite(c):
        raise ValueError("Expected three distinct positive finite eigenvalues")
    xs = np.asarray(xs, float)
    if y <= 0:
        return np.zeros_like(xs)
    out = gammainc(1.5, np.maximum(xs,0)/2)
    if not np.any(xs > y/c):
        return out
    span = c-a

    def branch(d, other, sign):
        # sign +1 starts at c, sign -1 at a. Both approach b.
        def rhs(t, state):
            K, E, tail, _ = state
            e, u = exp(-t), -expm1(-t)
            h = other+d*e
            m, complement = other*u/h, span*e/h
            rate = other/h
            dk = rate*(E-complement*K)/(2*m) if t else pi*other/(8*span)
            de = rate*complement*(E-K)/(2*m) if t else -pi*other/(8*span)
            z = b+d*e if sign > 0 else a+d*u
            x = y/z
            dx = sign*d*e*x/z
            prob = 1-tail if sign > 0 else tail
            return dk, de, d*e*K/(pi*sqrt(d*h)), dx*sqrt(x/(2*pi))*exp(-x/2)*prob

        init = gammainc(1.5,y/(2*c)) if sign > 0 else 0.
        sol = solve_ivp(rhs,(0,cutoff),[pi/2,pi/2,0.,init],method="DOP853",
                        dense_output=True,rtol=2e-12,atol=2e-14)
        if not sol.success:
            raise RuntimeError(sol.message)
        return sol.sol

    left = branch(c-b,b-a,1)
    right = branch(b-a,c-b,-1)
    marginal = left(cutoff)[3]-right(cutoff)[3]
    out[xs >= y/a] = marginal
    for sol, d, offset, mask in (
        (left,c-b,0.,(xs > y/c) & (xs <= y/b)),
        (right,b-a,marginal,(xs > y/b) & (xs < y/a))):
        if mask.any():
            e = np.abs(y-b*xs[mask])/(xs[mask]*d)
            out[mask] = offset+sol(-np.log(np.clip(e,exp(-cutoff),1.)))[3]
    return out


def reference(x,y,eigenvalues):
    """Condition on |Z2|, integrate the other two coordinates in polar form."""
    a,b,c = sorted(eigenvalues)
    if min(x,y) <= 0:
        return 0.
    stop = sqrt(min(x,y/b))
    cuts = [sqrt(v) for v in ((y-a*x)/(b-a),(c*x-y)/(c-b)) if 0 < v < stop**2]

    def f(z):
        r,s = x-z*z,y-b*z*z
        angle = atan2(sqrt(max(0,s-a*r)),sqrt(max(0,c*r-s)))
        rest = quad(lambda t: -expm1(-s/(2*(a+(c-a)*sin(t)**2))),
                    angle,pi/2,epsabs=2e-13,epsrel=2e-13)[0]
        return sqrt(2/pi)*exp(-z*z/2)*2/pi*(-angle*expm1(-r/2)+rest)
    return quad(f,0,stop,points=cuts,epsabs=2e-12,epsrel=2e-12)[0]
