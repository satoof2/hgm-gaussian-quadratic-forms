"""A=I, B positive definite. Group coordinates by distinct eigenvalue."""
import numpy as np
from scipy.integrate import solve_ivp, quad_vec
from scipy.special import gamma, gammainc
from scipy.stats import chi2


def derivative(x, y, state, lam, counts):
    """Return x and y derivatives, eliminating the final joint moment."""
    k = len(lam)
    z = y/x
    T, S = state[1:k+1], state[k+1:2*k+1]
    M = list(state[2*k+1:])
    M.append(sum((z-lam[i])*M[i] for i in range(k-1))/(lam[-1]-z))
    fx, fy = sum(T)/x, sum(v*w for v,w in zip(lam,S))/y
    f = sum(M)/x
    alpha = (sum(counts)-2)/(2*x)
    dx, dy = [fx], [fy]
    dx.extend((n*fx-t)/2-l*m for n,t,l,m in zip(counts,T,lam,M))
    dy.extend(M)
    dx.extend(M)
    dy.extend(((n*fy-s)/2-m)/l for n,s,l,m in zip(counts,S,lam,M))
    for n,l,m in zip(counts,lam,M[:-1]):
        my = (n*f/2-alpha*m)/(l-z)
        dx.append(alpha*m-m/2-z*my)
        dy.append(my)
    return dx,dy


def initial(x,y,lam,counts):
    """Use angular quadrature for three groups, Fourier inversion otherwise."""
    if len(lam) != 3:
        from hgm.fourier_init import initialize
        return initialize(x,y,lam,counts)
    a,b,c = lam
    z = y/x
    if not a < z < c or z == b:
        raise ValueError("Need an interior point away from eigenvalue rays")
    shapes = np.array(counts)/2
    n = sum(counts)
    norm = gamma(n/2)/np.prod(gamma(shapes))
    L = c-a
    def density(s):
        low = s < b
        r,d = (s-a,b-a) if low else (c-s,c-b)
        A,B,C = shapes if low else shapes[::-1]
        def integrand(theta):
            u,v = np.sin(theta),np.cos(theta)
            w = (d-r)/d + r*(1/d-1/L)*v*v
            frac = np.array([w,r/d*u*u,r/L*v*v])
            return frac*w**(A-1)*u**(2*B-1)*v**(2*C-1)
        scale = 2*norm*(r/d)**B*(r/L)**(C-1)/L
        val = scale*quad_vec(integrand,0,np.pi/2,epsabs=1e-11,epsrel=1e-11)[0]
        return val if low else val[::-1]

    def moments(s):
        g = density(s)
        R = min(x,y/s)
        p = R**(n/2-1)*np.exp(-R/2)/(2**(n/2)*gamma(n/2))
        return np.r_[sum(g)*gammainc(n/2,R/2), R*p*g if s<z else np.zeros(3),
                     R*p*g/s if s>z else np.zeros(3)]

    # Square distance to the middle knot dampens the logarithmic singularity.
    total = np.zeros(7)
    for sign, width in [(-1,b-a),(1,c-b)]:
        def transformed(t):
            s = b+sign*width*t*t
            if s == b:
                return np.zeros(7)
            return moments(s)*(2*width*t)
        split = np.sqrt(abs(z-b)/width) if sign*(z-b)>0 else None
        total += quad_vec(transformed,0,1,points=[split] if split else None,
                          epsabs=2e-10,epsrel=2e-10)[0]
    return np.r_[total,chi2.pdf(x,n)*density(z)[:-1]]


def transport(path,state,lam,counts):
    if len(lam)!=len(counts) or min(lam)<=0 or np.any(np.diff(lam)<=0):
        raise ValueError("Require ordered distinct positive eigenvalues")
    x,y = path[0]
    i = np.searchsorted(lam,y/x)
    if not 0<i<len(lam) or not all(a>0 and lam[i-1]*a<b<lam[i]*a for a,b in path):
        raise ValueError("Path must stay in one open sector")
    for (a,b),(u,v) in zip(path,path[1:]):
        def rhs(t,w):
            p,q = derivative(a+t*(u-a),b+t*(v-b),w,lam,counts)
            return (u-a)*np.array(p)+(v-b)*np.array(q)
        sol = solve_ivp(rhs,(0,1),state,method='DOP853',rtol=1e-11,atol=1e-13)
        if not sol.success:
            raise RuntimeError(sol.message)
        state = sol.y[:,-1]
    return state
