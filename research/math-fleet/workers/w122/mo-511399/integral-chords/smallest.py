def small_inputs(max_u):
    """The shifted cubic inequality bounds the two larger marks from u alone."""
    for u in range(1, max_u + 1):
        for v in range(u + 1, 4*u + 3):
            U, V = u + 1, v + 1
            bound = 4*U*V**2 // (v-u)**2
            for w in range(v + 1, bound):
                yield u, v, w
