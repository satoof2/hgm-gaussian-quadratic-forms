import unittest
import numpy as np
import mpmath as mp
from benchmarks.experiment import check
from hgm.bivariate import sweep
from hgm.pfaff import check_flatness, initial, transport


class TestCDF(unittest.TestCase):
    def test_grid(self):
        for y in (.2, 2., 20.):
            check(y)

    def test_near_boundary(self):
        with mp.workdps(45):
            x = mp.mpf('0.666668')
            a = mp.asin(mp.sqrt((2/x-1)/2))
            ref = 2/mp.pi*(-a*mp.expm1(-x/2)+mp.quad(
                lambda t: -mp.expm1(-1/(1+2*mp.sin(t)**2)), [a, mp.pi/2]))
            from hgm.bivariate import conditional
            self.assertLess(abs(conditional(float(x), 2)-ref), 1e-11)

    def test_rectangles(self):
        grid = np.linspace(-.1, 6, 51)
        values = np.array([sweep(grid, y) for y in grid])
        self.assertTrue(np.all(values[:, 0] == 0))
        self.assertTrue(np.all(values[0] == 0))
        self.assertGreaterEqual(np.diff(np.diff(values, axis=0), axis=1).min(), -1e-10)

    def test_paths(self):
        check_flatness()
        start, end = (1., 2.), (1.5, 2.6)
        a = transport([start, (1.5, 2.), end])
        b = transport([start, (1., 2.6), end])
        print('path gap, target error', max(abs(a-b)), max(abs(a-initial(*end))))
        np.testing.assert_allclose(a, b, atol=1e-10, rtol=0)
        np.testing.assert_allclose(a, initial(*end), atol=1e-10, rtol=0)
