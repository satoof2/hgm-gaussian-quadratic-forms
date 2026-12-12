"""Compare Fourier initialization and sector transport with Dirichlet splines."""
import csv
import sys
from time import perf_counter

import numpy as np
from scipy.interpolate import BSpline
from scipy.special import gammainc, gammaln, roots_legendre

from hgm.fourier_init import initialize
from hgm.moment_system import transport


def reference(x, y, lam, counts, order=32):
    """Independent weighted direction densities for even multiplicities."""
    if any(c % 2 for c in counts):
        raise ValueError("Even multiplicities required")
    knots = np.repeat(lam, np.array(counts)//2)
    a = len(knots)
    z = y/x
    edges = np.sort(np.append(lam, z))
    u, w = roots_legendre(order)
    half = np.diff(edges)[:, None]/2
    s = (edges[:-1, None] + half*(1+u)).ravel()
    weights = (half*w).ravel()
    # Weighting by P_i raises its Dirichlet parameter by one.
    g = np.column_stack([
        BSpline.basis_element(np.sort(np.append(knots, l)))(np.r_[s, z])
        * (c/2)/(lam[-1]-lam[0]) for l, c in zip(lam, counts)])
    r = np.minimum(x, y/s)
    rp = np.exp(a*np.log(r/2)-r/2-gammaln(a))
    F = weights @ (g[:-1].sum(axis=1)*gammainc(a, r/2))
    T = (weights*rp*(s < z)) @ g[:-1]
    S = (weights*rp*(s > z)/s) @ g[:-1]
    M = np.exp(a*np.log(x/2)-x/2-gammaln(a))/x*g[-1, :-1]
    return np.r_[F, T, S, M]


def run():
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('n k mode x z F ref_F abs_F max_state ref_change init_s segment_s'.split())
    for n, k in [(10,5),(20,5),(50,5),(100,5),(20,10),(50,25),(100,50)]:
        lam = np.arange(1, k+1)
        counts = [n//k]*k
        for mode in ("base", "spline_seed", "restart", "radial", "direct", "fine_radial"):
            compare(out, n, k, lam, counts, mode)


def compare(out, n, k, lam, counts, mode):
    prev = None
    for offset, frac in [(-1,.25),(0,.5),(1,.75)]:
        x = n+offset*np.sqrt(2*n)
        z = k//2+(.75 if mode.endswith("radial") else frac)
        point = x, x*z
        start = perf_counter()
        init = prev is None or mode == "direct" or (mode == "restart" and offset == 0)
        if mode == "spline_seed" and init:
            state = reference(*point, lam, counts, 64)
        elif mode == "fine_radial" and init:
            state = initialize(*point, lam, counts, order=64, step=.10)
        elif init:
            state = initialize(*point, lam, counts)
        else:
            state = transport([prev, point], state, lam, counts)
        elapsed = perf_counter()-start
        ref = reference(*point, lam, counts, 64)
        change = max(abs(ref-reference(*point, lam, counts)))
        err = abs(state-ref)
        out.writerow([n,k,mode,x,z,state[0],ref[0],err[0],max(err),change,
                      elapsed if init else '', elapsed if not init else ''])
        sys.stdout.flush()
        prev = point


if __name__ == '__main__':
    run()
