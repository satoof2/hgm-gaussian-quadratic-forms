from timeit import repeat
import numpy as np
from hgm.bivariate import polar, conditional, sweep


def grid(y):
    near = 10.**np.arange(-8, 0, 2)
    xs = y/3 + (2*y/3)*np.r_[np.linspace(0, 1, 101), near, 1-near]
    xs[100] = y
    return np.sort(xs)


def check(y):
    xs = grid(y)
    p, c = (np.array([f(x, y) for x in xs]) for f in (polar, conditional))
    h = sweep(xs, y)
    gap = max(abs(p-c))
    err = np.maximum(abs(h-p), abs(h-c))
    print(y, len(xs), gap, max(err), max(err/p))
    assert gap < 1e-11 and max(err) < 1e-8
    assert min(np.diff(h)) >= -1e-11 and min(h) >= 0 and max(h) <= 1


if __name__ == '__main__':
    for y in (.2, 2., 20.):
        check(y)
    for n in (1, 10, 100, 1000):
        xs = np.linspace(2/3, 2, n+2)[1:-1]
        print(n, *(round(1000*np.median(repeat(f, number=1, repeat=11)), 4)
                   for f in (lambda: sweep(xs, 2), lambda: [polar(x, 2) for x in xs])))
