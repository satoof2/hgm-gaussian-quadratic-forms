"""Matched forward/backward runs with dense output and a common Fourier seed."""
import csv
import sys
from statistics import median
from time import perf_counter

import numpy as np

from benchmarks.benchmark_transport import reference
from hgm.fourier_init import initialize
from hgm.radial import radial


def run():
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('n k direction mode init_s median_s min_s max_s abs_F max_state'.split())
    for n, k in [(10,5),(20,5),(50,5),(100,5),(20,10),(50,25),(100,50)]:
        lam = np.arange(1, k+1)
        counts = [n//k]*k
        z = k//2+.75
        grid = n+np.linspace(-1, 1, 21)*np.sqrt(2*n)
        ref = np.array([reference(x, z*x, lam, counts, 64) for x in grid])
        for direction, step in [('forward', 1), ('backward', -1)]:
            xs = grid[::step]
            start = perf_counter()
            seed = initialize(xs[0], z*xs[0], lam, counts, order=64, step=.10)
            init = perf_counter()-start
            times = {False: [], True: []}
            errors = {}
            for rep in range(8):
                for reduced in (bool(rep%2), not bool(rep%2)):
                    start = perf_counter()
                    values = radial(xs, z, seed, lam, counts, reduced=reduced)
                    elapsed = perf_counter()-start
                    if rep:
                        times[reduced].append(elapsed)
                    errors[reduced] = abs(values-ref[::step])
            for reduced, mode in [(False,'full'), (True,'reduced')]:
                t = times[reduced]
                err = errors[reduced]
                out.writerow([n,k,direction,mode,init,median(t),min(t),max(t),
                              err[:,0].max(),err.max()])
            sys.stdout.flush()


if __name__ == '__main__':
    run()
