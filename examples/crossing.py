"""Cross y=3x at fixed x, then continue inside the next sector."""
from hgm import initial, transport, connect

lam, counts = (1, 3, 4, 7), (1, 2, 1, 3)
x = 4.
left, right = 2.95*x, 3.05*x
u = initial(x, left, lam, counts)
v = connect(x, left, right, u, lam, counts)
w = transport([(x, right), (x, 14.)], v, lam, counts)
print(w[0])
assert abs(w[0] - initial(x, 14., lam, counts)[0]) < 1e-9
