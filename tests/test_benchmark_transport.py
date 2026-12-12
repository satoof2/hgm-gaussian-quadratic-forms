import unittest

import numpy as np

from benchmarks.benchmark_transport import reference
from hgm.moment_system import initial


class SplineReference(unittest.TestCase):
    def test_angular(self):
        for y in (6., 10.):
            args = (4., y, (1, 2, 4), (2, 4, 2))
            np.testing.assert_allclose(reference(*args), initial(*args),
                                       atol=1e-11, rtol=0)

    def test_odd(self):
        with self.assertRaises(ValueError):
            reference(4., 6., (1, 2, 4), (1, 2, 2))
