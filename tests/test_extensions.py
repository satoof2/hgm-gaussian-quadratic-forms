import unittest
from timeit import repeat
import numpy as np
from hgm.extensions import rotated_sweep, diagonal, distinct, repeated, noncommuting, slices, vector_polar
from hgm.bivariate import polar, sweep


class Extensions(unittest.TestCase):
    def test_extensions(self):
        for y in (.2, 2., 20.):
            xs = np.linspace(y/3, y, 21)
            e1 = max(abs(repeated(xs,y)-[diagonal(x,y,3) for x in xs]))
            e2 = max(abs(distinct(x,y)-diagonal(x,y,2)) for x in np.append(xs,y/2))
            e3 = max(abs(noncommuting(x,y)-slices(x,y)) for x in np.linspace(.4*y,1.5*y,21))
            grid = np.linspace(.4*y,1.5*y,21)
            e4 = max(abs(rotated_sweep(grid,y)-[slices(x,y) for x in grid]))
            print(y, e1, e2, e3, e4)
            self.assertLess(max(e1,e2,e3,e4), 1e-8)


if __name__ == '__main__':
    for n in (1,10,100,1000,10000):
        xs = np.linspace(2/3,2,n+2)[1:-1]
        ref = np.array([polar(x,2) for x in xs])
        for f in sweep, vector_polar:
            err = max(abs(f(xs,2)-ref))
            assert err < 1e-10
            ms = 1000*np.median(repeat(lambda: f(xs,2), number=1, repeat=11))
            print(n,f.__name__,ms,err)
