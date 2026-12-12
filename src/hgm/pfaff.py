"""Interior connection in state order (F,u,v,w,z)."""
from sympy import Matrix, symbols, zeros, lambdify, S

x, y = symbols('x y', positive=True)
D = (y-x)*(3*x-y)
c = 2-3*x/y
P = Matrix([
    [0, 1, 0, 0, 0],
    [0, -S.Half, -y/(2*x), 0, 0],
    [0, 0, -(1+D.diff(x)/D)/2, 0, 0],
    [0, 0, S.Half, 0, 0],
    [0, 0, c/2, 0, 0]])
Q = Matrix([
    [0, 0, 0, 1, 0],
    [0, 0, S.Half, 0, 0],
    [0, 0, -D.diff(y)/(2*D), 0, 0],
    [0, 0, -x/(2*y), -S.One/3, S.One/6],
    [0, 0, D/(2*y**2)-c*x/(2*y), S.One/6, -S.One/3-1/y]])

def check_flatness():
    curvature = P.diff(y) - Q.diff(x) + P*Q - Q*P
    assert curvature.applyfunc(lambda e: e.cancel()) == zeros(5)

connection = lambdify((x, y), (P, Q), 'numpy')


def initial(a, b):
    from math import acos, atan2, cos, exp, pi, sqrt
    from hgm.bivariate import polar, integral
    if not a < b < 3*a:
        raise ValueError("Require x < y < 3x")
    alpha = atan2(sqrt(b-a), sqrt(3*a-b))
    beta = acos(2-3*a/b)
    scale = exp(-a/2)/pi

    def moment(k):
        return integral(lambda t: cos(t)**k * exp(-b*(2-cos(t))/6),
                        0, beta)/(2*pi*sqrt(3))

    return [polar(a,b), scale*alpha, scale/sqrt((b-a)*(3*a-b)),
            moment(0), moment(1)]


def transport(path):
    from scipy.integrate import solve_ivp
    state = initial(*path[0])
    for (a,b), (end_x,end_y) in zip(path, path[1:]):
        if not end_x < end_y < 3*end_x:
            raise ValueError("Path leaves interior")
        dx, dy = end_x-a, end_y-b

        def rhs(t, values):
            p, q = connection(a+t*dx, b+t*dy)
            return (dx*p+dy*q) @ values

        sol = solve_ivp(rhs, (0,1), state, method='DOP853', atol=1e-13, rtol=1e-11)
        if not sol.success:
            raise RuntimeError(sol.message)
        state = sol.y[:, -1]
    return state
