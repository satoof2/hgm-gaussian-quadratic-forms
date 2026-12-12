import unittest
from math import sqrt, pi
import numpy as np
from scipy.integrate import quad
from scipy.special import gammainc, ellipkm1, ellipe
from hgm.moment_system import initial, transport
from hgm.fourier_init import initialize


def reference7(x,y):
    """Remove the eigenvalue-3 group and condition on the residual direction."""
    def integrand(s):
        # Size bias by three times the fraction of the eigenvalue-7 group.
        r = min(s-1,7-s)
        m = r/(6-r)
        K = ellipkm1(2*abs(s-4)/(6-r))
        J = (K-ellipe(m))/m if m else pi/4
        weighted = r/6*(K-J) if s<4 else (1-r/6)*K-r/6*J
        density = 3*weighted/(pi*sqrt(3*(6-r)))
        cut = (y/x-3)/(s-3) if s != 3 else -1
        def inner(v):
            return 5*v**4*gammainc(3.5,min(x,y/(3+v*v*(s-3)))/2)
        return density*quad(inner,0,1,points=[sqrt(cut)] if 0<cut<1 else None,
                            epsabs=1e-13,epsrel=1e-13)[0]
    return quad(integrand,1,7,points=[3,4,y/x],epsabs=1e-12,epsrel=1e-12)[0]


class Fourier(unittest.TestCase):
    def test_three(self):
        args = (1.,1.5,(1,2,3),(1,1,1))
        np.testing.assert_allclose(initialize(*args),initial(*args),atol=1e-10,rtol=0)

    def test_seven(self):
        lam, counts = (1,3,4,7),(1,2,1,3)
        for ratio in (2.,3.5,5.5):
            start = (5.,5*ratio)
            end = (5.4,5*ratio+1)
            w = initialize(*start,lam,counts)
            a = transport([start,(end[0],start[1]),end],w,lam,counts)
            b = transport([start,(start[0],end[1]),end],w,lam,counts)
            target = initialize(*end,lam,counts,order=64,step=.12)
            err = abs(a[0]-reference7(*end))
            print(ratio,max(abs(a-b)),max(abs(a-target)),err)
            self.assertLess(err,1e-10)
            np.testing.assert_allclose(a,b,atol=1e-10,rtol=0)
            np.testing.assert_allclose(a,target,atol=1e-10,rtol=0)

    def test_two(self):
        from hgm.bivariate import polar
        for y in (1.1,1.5,2.9):
            self.assertLess(abs(initial(1,y,(1,3),(1,1))[0]-polar(1,y)),1e-11)

    def test_uniform_simplex(self):
        from scipy.stats import irwinhall
        for k in (5,8,12):
            x,y = 2*k,2*k*(k/2+.3)
            ref = quad(lambda s: irwinhall.pdf(s-1,k-1)*gammainc(k,min(x,y/s)/2),
                       1,k,points=[*range(2,k),y/x],epsabs=1e-12,epsrel=1e-12)[0]
            err = abs(initial(x,y,np.arange(1,k+1),[2]*k)[0]-ref)
            print(k,err)
            self.assertLess(err,1e-10)
