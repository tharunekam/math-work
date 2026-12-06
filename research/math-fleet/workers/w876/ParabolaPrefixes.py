"""Finite checks for ParabolaPrefixes.md. Run with ordinary Python, without -O."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so validation assertions are active.")


# A base-3 digit pair represents a + b i in F_9, with i^2 = -1.
def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def mul(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a*c - b*d) % 3 + 3 * ((a*d + b*c) % 3)


def plus(x, y):
    return add(x[0], y[0]), add(x[1], y[1])


def shift(space, point):
    return frozenset(plus(point, v) for v in space)


def subspaces(ambient):
    known = {frozenset({(0, 0)})}
    fresh = list(known)
    while fresh:
        space = fresh.pop()
        for z in ambient - space:
            enlarged = space | shift(space, z) | shift(space, plus(z, z))
            if enlarged not in known:
                known.add(enlarged)
                fresh.append(enlarged)
    return known


def check_arbitrary_prefixes():
    ambient = frozenset(product(range(9), repeat=2))
    gamma = frozenset((x, mul(x, x)) for x in range(9))
    planes = {}
    for a in range(9):
        for u in range(1, 9):
            origin = (a, mul(a, a))
            affine = frozenset(add(a, mul(u, x)) for x in range(3))
            direction = frozenset(
                (mul(u, x), add(mul(mul(2, mul(a, u)), x), mul(mul(u, u), y)))
                for x, y in product(range(3), repeat=2))
            rich = shift(direction, origin)
            assert {x for x, y in gamma & rich} == affine
            planes[affine] = rich, direction
    assert len(planes) == 12
    for rich, direction in planes.values():
        for z in ambient - rich:
            assert len(gamma & shift(direction, z)) <= 1

    spaces = subspaces(ambient)
    assert len(spaces) == 212
    checked = rich_prefixes = 0
    for space in spaces:
        todo = set(ambient)
        while todo:
            prefix = shift(space, next(iter(todo)))
            todo.difference_update(prefix)
            points = gamma & prefix
            checked += 1
            for rich, direction in planes.values():
                s = len(points & rich)
                if s:
                    j = len(space & direction)
                    assert s*(s-1) + 1 <= j
                    assert len(points) <= 3 + len(space)//j - 1
                    rich_prefixes += 1
    assert checked == 2452
    return checked, rich_prefixes


def check_quadratic_step():
    squares = {mul(z, z) for z in range(9)}
    d = next(i for i in range(1, 9) if i not in squares)
    # F_81 = F_9[v]/(v^2 - d). Record the square of every field element.
    graph = []
    for a, b in product(range(9), repeat=2):
        square = (add(mul(a, a), mul(d, mul(b, b))), mul(2, mul(a, b)))
        graph.append(((a, b), square))
    subs = [{0}, set(range(9))]
    lines = {frozenset({0, x, mul(2, x)}) for x in range(1, 9)}
    subs.extend(lines)
    assert len(subs) == 6
    for u in subs:
        for w in subs:
            count = sum(x[1] in u and y[1] in w for x, y in graph)
            assert count == 9 + (len(u)-1)*len(w)
    return len(subs)**2


if __name__ == "__main__":
    prefixes, rich_cases = check_arbitrary_prefixes()
    boxes = check_quadratic_step()
    print(f"F9: 12 affine subfields, {prefixes} affine prefixes, {rich_cases} rich intersections")
    print(f"F81 over F9: all {boxes} product-space counts agree")
