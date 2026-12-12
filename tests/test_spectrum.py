import unittest
import numpy as np
from hgm.spectrum import sweep, reference
from hgm.elliptic_hgm import sweep_distinct


class Spectrum(unittest.TestCase):
    def test_spectra(self):
        for abc in [(1,2,3),(.5,1.7,5),(1,1.001,4),(1,3.999,4)]:
            a,b,c = abc
            ratios = np.r_[np.linspace(a,b,7),np.linspace(b,c,7)[1:],
                           b-(b-a)*1e-7,b+(c-b)*1e-7]
            for y in (.2,2.,20.):
                xs = y/ratios
                h = sweep(xs,y,abc)
                ref = np.array([reference(x,y,abc) for x in xs])
                print(abc,y,max(abs(h-ref)))
                np.testing.assert_allclose(h,ref,atol=1e-9,rtol=0)
                if abc == (1,2,3):
                    np.testing.assert_allclose(h,sweep_distinct(xs,y),atol=1e-10,rtol=0)
