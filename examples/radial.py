from hgm import radial_grid

xs = [5., 7., 9.]
states = radial_grid(xs, 3.5, (1, 3, 4, 7), (1, 2, 1, 3))
for x, F in zip(xs, states[:, 0]):
    print(f"F({x:g}, {3.5*x:g}) = {F:.8f}")
