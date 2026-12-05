"""Replay the inverse-stable construction using actual signed modular matrices."""
from sys import argv


def check(n, depth=10):
    s = (0, n-1, 1, 0)
    t = (1, 1, 0, 1)
    ident = (1, 0, 0, 1)

    def mul(a, b):
        h, i, j, k = a
        x, y, z, w = b
        return ((h*x+i*z)%n, (h*y+i*w)%n, (j*x+k*z)%n, (j*y+k*w)%n)

    def inv(x):
        a, b, c, d = x
        return (d, -b%n, -c%n, a)

    def neg(x):
        return tuple(-a%n for a in x)

    def reflect(x):
        a, b, c, d = x
        return (a, -b%n, -c%n, d)

    def neighbors(x):
        a, b, c, d = x
        return ((b,-a%n,d,-c%n),(-b%n,a,-d%n,c),
                (a,(a+b)%n,c,(c+d)%n),(a,(b-a)%n,c,(d-c)%n))

    letter = {"s": s, "T": t, "t": inv(t)}
    p = [ident]
    for l in "TsTststtttstsTsT":
        p.append(mul(p[-1], letter[l]))
    mid = inv(p[8])
    p = [mul(mid, x) for x in p]
    t2 = 128**2
    g = (0, -t2%n, pow(t2,-1,n), 0)
    points = {mul(inv(a),mul(g,b)) for a in p for b in p}
    f = points | {neg(x) for x in points}
    assert {inv(x) for x in f} == f
    assert {reflect(x) for x in f} == f
    assert all((a*d-b*c)%n == 1 for a,b,c,d in f)
    seen = set(f)
    layers = [f]
    for j in range(depth):
        layer = {y for x in layers[-1] for y in neighbors(x)} - seen
        seen.update(layer)
        layers.append(layer)
    live = set(layers[-1])
    for layer in reversed(layers[:-1]):
        live = {v for v in layer if any(w in live for w in neighbors(v))}
        assert live == layer
    assert [len(x) for x in layers] == [34*k for k in (17,15,26,38,64,102,166,268,434,702,1136)[:depth+1]]
    return [n]+[len(l) for l in layers]


if __name__ == "__main__":
    for n in map(int, argv[1:]):
        print(*check(n), sep=",", flush=True)
