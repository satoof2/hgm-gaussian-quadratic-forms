"""Measure radial error propagation separately from solver error."""
import csv
import sys

import numpy as np
from scipy.integrate import solve_ivp

from benchmarks.benchmark_transport import reference
from hgm.fourier_init import initialize
from hgm.radial import radial


def integrate(rhs, x0, x1, u, tol):
    sol = solve_ivp(rhs, (x0, x1), u, method="DOP853", rtol=tol, atol=tol/100)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.y[:, -1]


def propagate(x0, x1, z, lam, seed, tol):
    # Specialization of Corollary 2 to all multiplicities two.
    k = len(lam)
    m0 = seed[2*k+1:]
    m = np.r_[m0, (z-lam[:-1]) @ m0/(lam[-1]-z)]
    forcing = (1-z/lam)*m
    b = seed[1:k+1].sum()/x0

    def rhs(x, u):
        s = u[1:]
        factor = np.exp((k-1)*np.log(x/x0)-(x-x0)/2)
        c = (lam @ s)/(z*x)
        return np.r_[b*factor+z*c, forcing*factor+(z/lam)*(c-s/2)]

    return integrate(rhs, x0, x1, np.r_[seed[0], seed[k+1:2*k+1]], tol)


def sensitivities(x0, x1, z, lam):
    k = len(lam)
    # Factor out exp(-z/2 * (x-x0)) on backward runs to keep entries bounded.
    shift = -z/2 if x1 < x0 else 0.
    scale = np.exp(shift*(x1-x0))
    diag = (-z/(2*lam)-shift)[:, None]

    def rhs(x, flat):
        s = flat.reshape(k, -1)
        return (diag*s + (lam @ s)/(x*lam[:, None])).ravel()

    phi = integrate(rhs, x0, x1, np.eye(k).ravel(), 1e-12).reshape(k, k)
    _, sv, vh = np.linalg.svd(phi)
    response = integrate(rhs, x0, x1, vh[0], 1e-12)
    return scale*sv[0], scale*np.linalg.norm(response), scale*np.linalg.norm(phi[:, 0])


def taylor(x0, x1, z, lam, seed, digits, degree):
    """Independent Decimal Taylor integration of F,S and the common M scale."""
    from decimal import Decimal as D, localcontext
    with localcontext() as ctx:
        ctx.prec = digits
        k = len(lam)
        l = list(map(D, range(1, k+1)))
        x, end, z = map(D, (x0, x1, z))
        f, *rest = map(D, seed)
        b = sum(rest[:k])/x
        s = rest[k:2*k]
        m = rest[2*k:]
        m.append(sum((z-i)*v for i,v in zip(l,m))/(l[-1]-z))
        d = [z/i for i in l]
        force = [(1-r)*v for r,v in zip(d,m)]
        scale = D(1)
        steps = int(np.ceil(abs(x1-x0)/2))
        h = (end-x)/steps
        for _ in range(steps):
            # Coefficients in powers of t, x(t)=x+h*t. Sum at t=1.
            sj, lj = s, scale
            prev_l = prev_q = D(0)
            for j in range(degree):
                q = (sum(i*v for i,v in zip(l,sj))-h*prev_q)/x
                dt = h/(j+1)
                f += dt*(b*lj+q)
                sj = [dt*(g*lj+(q/z-v/2)*r) for g,v,r in zip(force,sj,d)]
                s = [a+v for a,v in zip(s,sj)]
                prev_q = q
                prev_l, lj = lj, dt*((k-1-j-x/2)*lj-h*prev_l/2)/x
                scale += lj
            x += h
        return f


def run():
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(('n k direction length rtol sigma unit_gain e1_gain seed_gap_inf '
                  'delta_F delta_S_inf fourier_F refseed_F fourier_S_inf refseed_S_inf '
                  'residual_F ref_quad_change original_F seed_F solver_F taylor_change').split())
    for k in (25, 50):
        n = 2*k
        lam, counts = np.arange(1, k+1), [2]*k
        z = k//2+.75
        grid = n+np.linspace(-1, 1, 21)*np.sqrt(2*n)
        for direction, xs in [('forward', grid), ('backward', grid[::-1])]:
            x0 = xs[0]
            seed = initialize(x0, z*x0, lam, counts, order=64, step=.10)
            ref = reference(x0, z*x0, lam, counts, 64)
            gap = np.max(abs(seed-ref))
            original = radial(xs, z, seed, lam, counts)[-1, 0]
            for x1 in (x0+np.sign(xs[-1]-x0)*.25, x0+np.sign(xs[-1]-x0)*2, xs[-1]):
                target = reference(x1, z*x1, lam, counts, 64)
                change = max(abs(target-reference(x1, z*x1, lam, counts, 32)))
                goal = np.r_[target[0], target[k+1:2*k+1]]
                gains = sensitivities(x0, x1, z, lam)
                # Rescale the seed difference before solving the linear system.
                delta = propagate(x0, x1, z, lam, (seed-ref)/gap, 2e-13)*gap
                from decimal import Decimal
                check = taylor(x0, x1, z, lam, seed, 65, 150)
                high = taylor(x0, x1, z, lam, seed, 85, 180)
                for tol in (1e-8, 1e-11, 2e-13):
                    raw = propagate(x0, x1, z, lam, seed, tol)
                    a = raw-goal
                    b = propagate(x0, x1, z, lam, ref, tol)-goal
                    out.writerow([n,k,direction,abs(x1-x0),tol,*gains,gap,
                                  delta[0],max(abs(delta[1:])),a[0],b[0],
                                  max(abs(a[1:])),max(abs(b[1:])),a[0]-delta[0],
                                  change,original-goal[0] if x1 == xs[-1] else '',
                                  float(high-Decimal(goal[0])), float(Decimal(raw[0])-high),
                                  float(abs(high-check)/max(1,abs(high)))])
                sys.stdout.flush()


if __name__ == '__main__':
    run()
