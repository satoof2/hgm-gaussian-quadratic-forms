import unittest
from timeit import repeat
import numpy as np
from hgm.extensions import diagonal, distinct
from hgm.elliptic_hgm import branches, sweep_distinct, vector_rule


class Elliptic(unittest.TestCase):
    def test_boundary(self):
        for y in (.2, 2., 20.):
            eps = 10.**np.arange(-12,0,2)
            xs = y*np.r_[np.linspace(1/3,1,21), .5, .5-eps, .5+eps, 0., 1.1]
            h = sweep_distinct(xs,y)
            p = np.array([diagonal(x,y,2) for x in xs])
            q = np.array([distinct(x,y) for x in xs])
            drift = max(abs(h-sweep_distinct(xs,y,40)))
            print(y,len(xs),max(abs(p-q)),max(abs(h-p)),max(abs(h-q)),drift)
            np.testing.assert_allclose(vector_rule()(xs,y),q,rtol=0,atol=1e-10)
            self.assertLess(max(abs(p-q)),1e-11)
            np.testing.assert_allclose(h,p,rtol=0,atol=1e-9)
            self.assertLess(drift,1e-11)
            self.assertAlmostEqual(branches(y)(34)[2],.5,places=10)
            self.assertGreaterEqual(min(np.diff(h[np.argsort(xs)])), -1e-11)


if __name__ == '__main__':
    vector = vector_rule()
    for n in (1,10,100,1000,10000):
        xs = np.linspace(2/3,2,n+2)[1:-1]
        print(n, "gap", max(abs(vector(xs,2)-sweep_distinct(xs,2))))
        methods = {"HGM": lambda: sweep_distinct(xs,2), "vector": lambda: vector(xs,2)}
        if n <= 100:
            methods["nested"] = lambda: [diagonal(x,2,2) for x in xs]
        for name, f in methods.items():
            print(name,1000*np.median(repeat(f,number=1,repeat=5)))
