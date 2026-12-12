"""CDF of (U+V, U+3V) for independent chi-square(1) U,V."""
from math import atan2, cos, erf, exp, expm1, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp


def integral(f, a, b):
    return quad(f, a, b, epsabs=2e-13, epsrel=2e-13)[0]


def polar(x, y):
    if min(x, y) <= 0:
        return 0.
    a = atan2(sqrt(max(y-x, 0)), sqrt(max(3*x-y, 0)))
    return 2/pi * (-a*expm1(-x/2) + integral(
        lambda t: -expm1(-y/(2+4*sin(t)**2)), a, pi/2))


def conditional(x, y):
    """Condition on |Z1| = sqrt(min(x,y)) sin(t)."""
    if min(x, y) <= 0:
        return 0.
    r = sqrt(min(x, y))
    split = atan2(sqrt(max(3*x-y, 0)), sqrt(max(y-x, 0)))

    def integrand(t):
        u = (r*sin(t))**2
        limit = max(0., min(x-u, (y-u)/3))
        return sqrt(2/pi)*r*cos(t)*exp(-u/2)*erf(sqrt(limit/2))

    return integral(integrand, 0, split) + integral(integrand, split, pi/2)


def sweep(xs, y):
    """Evaluate a finite 1-D array of thresholds at fixed finite y."""
    xs = np.asarray(xs, dtype=float)
    out = np.zeros_like(xs)
    if y <= 0:
        return out
    left = (xs > 0) & (xs <= y/3)
    out[left] = -np.expm1(-xs[left]/2)
    if np.any(xs >= y):
        out[xs >= y] = polar(y, y)
    mid = (xs > y/3) & (xs < y)
    if not mid.any():
        return out

    # x = y/(2+cos(t)). State (F, F_x, exp(-x/2)/(2 pi)).
    def rhs(t, state):
        _, u, q = state
        dx = y*sin(t)/(2+cos(t))**2
        return dx*u, -dx*u/2-q, -dx*q/2

    x = xs[mid]
    t = 2*np.arctan2(np.sqrt(np.maximum(3*x-y, 0)), np.sqrt(y-x))
    q = exp(-y/6)/(2*pi)
    sol = solve_ivp(rhs, (0, float(t.max())), [-expm1(-y/6), pi*q, q],
                    method='DOP853', dense_output=True, atol=1e-13, rtol=1e-11)
    if not sol.success:
        raise RuntimeError(sol.message)
    out[mid] = sol.sol(t)[0]
    return out
