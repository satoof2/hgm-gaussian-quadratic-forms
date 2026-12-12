"""Fixed-y CDF for A=I3, B=diag(1,2,3)."""
from math import exp, expm1, pi, sqrt
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import gammainc


def branches(y, cutoff=34.):
    """Integrate both branches toward x=y/2. Return dense state."""
    def rhs(t, state):
        K, E, tail, _, _ = state
        e = exp(-t)
        m = -expm1(-t)
        s = e/(1+m)
        speed = 2*e/(1+m)**2  # -ds/dt
        dk = (E-e*K)/(2*m) if t else pi/8
        de = e*(E-K)/(2*m) if t else -pi/8

        def change(sign, prob):
            x = y/(2+sign*s)
            dx = sign*speed*x/(2+sign*s)
            return dx*sqrt(x/(2*pi))*exp(-x/2)*prob

        return (dk, de, speed*K/(pi*sqrt(1+s)),
                change(1, 1-tail), change(-1, tail))

    sol = solve_ivp(rhs, (0,cutoff), [pi/2,pi/2,0.,gammainc(1.5,y/6),0.],
                    method='DOP853', dense_output=True, rtol=2e-12, atol=2e-14)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.sol


def sweep_distinct(xs, y, cutoff=34.):
    xs = np.asarray(xs, float)
    if y <= 0:
        return np.zeros_like(xs)
    out = gammainc(1.5, np.maximum(xs,0)/2)
    inside = (xs > y/3) & (xs < y)
    if not np.any(xs > y/3):
        return out
    sol = branches(y, cutoff)
    # Right branch starts at zero and carries F(x,y)-F(y,y).
    left, right = sol(cutoff)[3:]
    marginal = left-right
    out[xs >= y] = marginal
    if inside.any():
        x = xs[inside]
        s = np.minimum(1., np.abs(y-2*x)/x)
        t = -np.log(np.maximum(2*s/(1+s), exp(-cutoff)))
        l, r = sol(t)[3:]
        out[inside] = np.where(x <= y/2, l, marginal+r)
    return out


def vector_rule(order=32):
    """Precompute nodes for an independent radial CDF quadrature."""
    from scipy.special import roots_legendre, ellipkm1
    nodes, weights = roots_legendre(order)
    nodes, weights = (nodes+1)/2, weights/2

    def evaluate(xs, y):
        xs = np.asarray(xs, float)
        if y <= 0:
            return np.zeros_like(xs)
        x = xs[:, None]
        split = np.clip(np.abs(y-2*x)/np.maximum(x,y/3),0,1)**.25
        result = np.zeros(len(xs))
        for start, width in ((0.,split),(split,1-split)):
            u = np.where(width == 0, 1., start+width*nodes)
            s = u**4
            g = ellipkm1(2*s/(1+s))/(pi*np.sqrt(1+s))
            integrand = sum(gammainc(1.5,np.maximum(0,np.minimum(x,y/(2+d*s)))/2)
                            for d in (-1,1))
            result += np.sum(weights*width*4*u**3*g*integrand,axis=1)
        return result
    return evaluate
