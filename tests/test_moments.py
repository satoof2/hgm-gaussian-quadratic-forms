import unittest
import sympy as sp
import numpy as np
from hgm.moment_system import derivative, initial, transport
from hgm.spectrum import reference


class Moments(unittest.TestCase):
    def test_flatness(self):
        x,y = sp.symbols('x y')
        for lam,counts in [((1,2,3),(1,1,1)),((1,2,3),(2,2,2)),((1,3,4,7),(1,2,1,3))]:
            w = sp.symbols('w:'+str(3*len(lam)))
            p,q = [sp.Matrix(v).jacobian(w) for v in derivative(x,y,w,lam,counts)]
            curvature = p.diff(y)-q.diff(x)+p*q-q*p
            for entry in curvature:
                self.assertEqual(sp.cancel(entry),0)

    def test_paths(self):
        lam = (1,2,3)
        for counts in [(1,1,1),(2,2,2)]:
            for h in (1.5,2.5):
                start,end = (1.,h),(1.1,h+.2)
                state = initial(*start,lam,counts)
                target = initial(*end,lam,counts)
                a = transport([start,(1.1,h),end],state,lam,counts)
                b = transport([start,(1.,h+.2),end],state,lam,counts)
                print(counts,h,max(abs(a-b)),max(abs(a-target)))
                np.testing.assert_allclose(a,b,atol=1e-10,rtol=0)
                np.testing.assert_allclose(a,target,atol=1e-9,rtol=0)
                if counts == (1,1,1):
                    self.assertLess(abs(a[0]-reference(*end,lam)),1e-10)
                else:
                    # Three independent chi-square(2) variables, uniform simplex.
                    from scipy.integrate import quad
                    from scipy.special import gammainc
                    x,y = end
                    val = quad(lambda s: (1-abs(s-2))*gammainc(3,min(x,y/s)/2),
                               1,3,points=[2,y/x])[0]
                    self.assertLess(abs(a[0]-val),1e-10)
