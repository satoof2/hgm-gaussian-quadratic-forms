import unittest

import numpy as np

from benchmarks.benchmark_transport import reference
from hgm.fourier_init import initialize
from hgm.radial import radial, radial_grid


class Radial(unittest.TestCase):
    def test_spline_both_directions(self):
        lam, counts = (1, 2, 4, 7), (2, 4, 6, 2)
        xs = np.linspace(10, 18, 9)
        ref = np.array([reference(x, 3*x, lam, counts) for x in xs])
        for step in (1, -1):
            # Test both query orders on the full interval with forward integration.
            np.testing.assert_allclose(radial_grid(xs[::step], 3, lam, counts),
                                       ref[::step], atol=1e-10, rtol=0)
            # Backward integration is only a local consistency check.
            sub = slice(None) if step == 1 else slice(-1, -4, -1)
            for reduced in (True, False):
                actual = radial(xs[sub], 3, ref[sub][0], lam, counts,
                                reduced=reduced)
                np.testing.assert_allclose(actual, ref[sub], atol=1e-10, rtol=0)

    def test_odd_groups(self):
        args = (1, 3, 4, 7), (1, 2, 1, 3)
        seed = initialize(5, 17.5, *args)
        result = radial([5, 6], 3.5, seed, *args)
        np.testing.assert_allclose(result[-1], initialize(6, 21, *args),
                                   atol=1e-10, rtol=0)

    def test_reordered_duplicates(self):
        xs = [22, 18, 22, 20]
        lam, counts = np.arange(1, 11), [2]*10
        ref = [reference(x, 5.75*x, lam, counts) for x in xs]
        np.testing.assert_allclose(radial_grid(xs, 5.75, lam, counts), ref,
                                   atol=1e-10, rtol=0)

    def test_invalid(self):
        for xs, z in [([1, 2], 2), ([1, 1], 1.5), ([2, 3, 1], 1.5)]:
            with self.assertRaises(ValueError):
                radial(xs, z, np.zeros(9), (1, 2, 3), (1, 1, 1))
