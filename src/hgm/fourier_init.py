"""Initialize moment_system by Fourier inversion of weighted direction densities."""
import numpy as np
from scipy.special import gammainc, gammaln, roots_legendre


def initialize(x, y, lam, counts, order=48, step=.16):
    lam = np.asarray(lam, float)
    counts = np.asarray(counts, float)
    if (lam.ndim != 1 or lam.size < 2 or counts.shape != lam.shape or
            not np.all(np.isfinite(lam)) or not np.all(np.isfinite(counts)) or
            np.any(lam <= 0) or np.any(np.diff(lam) <= 0) or
            np.any(counts < 1) or np.any(counts != np.floor(counts))):
        raise ValueError("Require increasing positive eigenvalues and positive multiplicities")
    if not (0 < x < np.inf and 0 < y < np.inf and 0 < step <= 1):
        raise ValueError("Require finite positive thresholds and 0 < step <= 1")
    z = y/x
    if not lam[0] < z < lam[-1] or z in lam:
        raise ValueError("Require a point inside an open sector")
    alpha = counts/2
    shape = sum(alpha)
    scale = lam[-1]-lam[0]
    knots = np.sort(np.append(lam,z))
    nodes, weights = roots_legendre(order)
    # A sine-square substitution at both ends of every interval.
    angle = (nodes+1)*np.pi/4
    widths = np.diff(knots)[:,None]
    inner = np.pi/2*np.sin(angle)**2
    s = (knots[:-1,None]+widths*np.sin(inner)**2).ravel()
    w = (widths*weights*np.pi/4*np.sin(2*angle)*np.pi/2*np.sin(2*inner)).ravel()
    # Preserve tiny distances to endpoints even when s rounds to a knot.
    left = knots[:-1,None,None]-lam+widths[:,:,None]*np.sin(inner[:,None])**2
    right = knots[1:,None,None]-lam-widths[:,:,None]*np.cos(inner[:,None])**2
    differences = np.where(inner[:,None] < np.pi/4,left,right).reshape(-1,len(lam))
    delta = np.vstack((differences,z-lam))/scale
    below = np.repeat(knots[1:] <= z,order)
    nearest = np.min(abs(delta))
    if nearest == 0:
        raise ValueError("Quadrature node rounded to an eigenvalue")
    t = np.exp(np.arange(-36,36-np.log(nearest),step))
    g = np.empty_like(delta)
    for j in range(0,len(delta),32):
        b = 1+1j*t[:,None,None]*delta[None,j:j+32,:]
        phi = np.exp(-np.sum(alpha*np.log(b),axis=2))
        g[j:j+32] = step/(np.pi*scale)*alpha*np.sum(
            t[:,None,None]*(phi[:,:,None]/b).real,axis=0)
    r = np.minimum(x,y/s)
    rp = np.exp(shape*np.log(r/2)-r/2-gammaln(shape))
    weighted = w[:,None]*g[:-1]
    F = np.sum(weighted.sum(axis=1)*gammainc(shape,r/2))
    T = (below*rp) @ weighted
    S = ((~below)*rp/s) @ weighted
    M = np.exp(shape*np.log(x/2)-x/2-gammaln(shape))/x*g[-1,:-1]
    return np.r_[F,T,S,M]
