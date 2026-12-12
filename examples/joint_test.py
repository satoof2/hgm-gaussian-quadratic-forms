"""Calibrate two upper-tail tests under the common Gaussian null in Section 1."""
from math import exp, expm1

from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.stats import chi2

from hgm import initial


def thresholds(tail):
    # X = R1 + R2 and Y = R1 + 3 R2, with independent chi-square(2) terms.
    x = chi2.isf(tail, 4)
    y = brentq(lambda t: (3 * exp(-t / 6) - exp(-t / 2)) / 2 - tail, 0, 100)
    return x, y


def rejection(tail):
    x, y = thresholds(tail)
    return 1 - initial(x, y, (1, 3), (2, 2))[0]


def direct(x, y):
    """Independently integrate the conditional CDF given R2 = r."""
    def integrand(r):
        limit = min(x - r, y - 3 * r)
        return -expm1(-limit / 2) * exp(-r / 2) / 2

    return quad(integrand, 0, min(x, y / 3), points=[(y - x) / 2])[0]


if __name__ == "__main__":
    target = 0.05
    calibrated = brentq(lambda a: rejection(a) - target, target / 2, target)
    for tail in (target, calibrated):
        x, y = thresholds(tail)
        total = rejection(tail)
        if abs(1 - direct(x, y) - total) > 1e-10:
            raise ArithmeticError("Conditional integration disagrees with initialization")
        print(f"individual={tail:.4%}  x={x:.5f}  y={y:.5f}  overall={total:.4%}")
