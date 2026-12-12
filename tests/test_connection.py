"""Run as a script for the per-component crossing table (CSV)."""
import csv
import sys
import unittest
from time import perf_counter
import numpy as np
from scipy.integrate import quad
from scipy.special import gammainc, ellipkm1, ellipe
from hgm.connection import connect
from hgm.fourier_init import initialize
from hgm.moment_system import transport
from hgm.spectrum import reference
from tests.test_fourier import reference7


def split_reference7(x,y):
    """Same conditioning as reference7, with dyadic panels near s=3."""
    z = y/x
    def outer(s):
        r = min(s-1,7-s)
        m = r/(6-r)
        K = ellipkm1(2*abs(s-4)/(6-r))
        J = (K-ellipe(m))/m if m else np.pi/4
        weighted = r/6*(K-J) if s<4 else (1-r/6)*K-r/6*J
        density = 3*weighted/(np.pi*np.sqrt(3*(6-r)))
        cut = (z-3)/(s-3) if s != 3 else -1
        def inner(v):
            return 5*v**4*gammainc(3.5,min(x,y/(3+v*v*(s-3)))/2)
        return density*quad(inner,0,1,points=[np.sqrt(cut)] if 0<cut<1 else None,
                            epsabs=1e-13,epsrel=1e-13)[0]
    points = [3.,4.,z]
    d = 2*(z-3)
    while d and 1 < 3+d < 7:
        points.append(3+d)
        d *= 2
    return quad(outer,1,7,points=points,limit=200,epsabs=1e-12,epsrel=1e-12)[0]


def cdf(x,y,n):
    if n == 3:
        return reference(x,y,(1,2,3))
    if n == 6:
        return quad(lambda s: (1-abs(s-2))*gammainc(3,min(x,y/s)/2),
                    1,3,points=[2,y/x],epsabs=1e-13,epsrel=1e-13)[0]
    return reference7(x,y)


def trials():
    x = 4.
    for lam,counts in [((1,2,3),(1,1,1)),((1,2,3),(2,2,2)),
                       ((1,3,4,7),(1,2,1,3))]:
        n,k = sum(counts),len(lam)
        for j in range(1,k-1):
            b = lam[j]
            for h in (1e-2,1e-4,1e-6,1e-8):
                lo, hi = x*(b-h*(b-lam[j-1])),x*(b+h*(lam[j+1]-b))
                for start,end in ((lo,hi),(hi,lo)):
                    t = perf_counter()
                    w = initialize(x,start,lam,counts)
                    t1 = perf_counter()
                    a = connect(x,start,end,w,lam,counts)
                    t2 = perf_counter()
                    base = initialize(x,end,lam,counts)
                    t3 = perf_counter()
                    target = initialize(x,end,lam,counts,order=64,step=.12)
                    fine = connect(x,start,end,w,lam,counts,order=32,step=.12)
                    ref = cdf(x,end,n)
                    split = split_reference7(x,end) if n==7 else ref
                    refined_start = initialize(x,start,lam,counts,order=96,step=.12)
                    refined = connect(x,start,end,refined_start,lam,counts,order=32,step=.12)
                    row = dict(n=n,knot=b,h=h,y0=start,y1=end,method='local_fourier',
                               init_ms=1000*(t1-t),connect_ms=1000*(t2-t1),
                               restart_ms=1000*(t3-t2),cdf_error=abs(a[0]-ref),
                               split_gap=abs(ref-split),refined_error=abs(refined[0]-split),
                               restart_error=abs(base[0]-ref),refined_gap=max(abs(a-fine)))
                    names = ['F']+[f'{s}{i+1}' for s in 'TSM' for i in range(k)]
                    def full(state):
                        m = state[1+2*k:]
                        return np.r_[state,(end/x-np.array(lam[:-1]))@m/(lam[-1]-end/x)]
                    row.update(zip(names,abs(full(a)-full(target))))
                    yield row


class Connection(unittest.TestCase):
    def test_crossings(self):
        rows = list(trials())
        self.assertEqual(len(rows),32)
        for row in rows:
            with self.subTest(n=row['n'],knot=row['knot'],h=row['h'],y0=row['y0']):
                self.assertLess(row['cdf_error'],1e-8)
                self.assertLess(row['refined_error'],1e-10)
                self.assertLess(row['refined_gap'],1e-10)
                for key,value in row.items():
                    if key[0] in 'FTSM':
                        self.assertLess(value,1e-8,key)

    def test_continue_after_crossing(self):
        lam, counts = (1,3,4,7),(1,2,1,3)
        for h in (.01,.05):
            path = [(4,8),(4,12-4*h),(4,12+4*h),(4,16-4*h),(4,16+12*h),(4,20)]
            for points in (path,path[::-1]):
                state = initialize(*points[0],lam,counts)
                for i,(a,b) in enumerate(zip(points,points[1:])):
                    if i%2:
                        state = connect(a[0],a[1],b[1],state,lam,counts)
                    else:
                        state = transport([a,b],state,lam,counts)
                err = abs(state-initialize(*points[-1],lam,counts))
                print("two crossings", h, points[-1], "CDF", err[0], "state", max(err))
                self.assertLess(err[0],1e-8)
                # Wider bridges avoid long outward propagation from a singular ray.
                if h == .05:
                    self.assertLess(max(err),1e-9)

    def test_domain(self):
        lam, counts = (1,3,4,7),(1,2,1,3)
        w = initialize(1,2,lam,counts)
        for end in (2.5,3,5,7):
            with self.assertRaises(ValueError):
                connect(1,2,end,w,lam,counts)
        with self.assertRaises(ValueError):
            transport([(1,2),(1,3.1)],w,lam,counts)


if __name__ == '__main__':
    rows = list(trials())
    writer = csv.DictWriter(sys.stdout,dict.fromkeys(key for row in rows for key in row),
                            lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
