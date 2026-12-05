"""Exact right Cayley matrices for the integral projective modular group."""
from collections import Counter

S = (0, -1, 1, 0)
T = (1, 1, 0, 1)
t = (1, -1, 0, 1)
I = (1, 0, 0, 1)
moves = {"s": S, "T": T, "t": t}


def canonical(q):
    return tuple(-a for a in q) if next(a for a in q if a) < 0 else tuple(q)


def multiply(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return canonical((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def inverse(q):
    a, b, c, d = q
    return canonical((d, -b, -c, a))


def reflection(q):
    a, b, c, d = q
    return canonical((a, -b, -c, d))


def neighbors(q):
    return [multiply(q, g) for g in moves.values()]


def analyze(word):
    path = [I]
    for letter in word:
        path.append(multiply(path[-1], moves[letter]))
    base = inverse(path[len(word)//2])
    path = [multiply(base, q) for q in path]
    core = set(path)
    assert len(core) == len(word)+1
    for i, v in enumerate(path):
        actual = set(neighbors(v)) & core
        expected = set(path[max(0, i-1):i] + path[i+1:i+2])
        assert actual == expected
    count = Counter(w for v in core for w in neighbors(v) if w not in core)
    assert max(count.values()) == 2
    box = max(abs(i) for q in core | set(count) for i in q)
    layers = [core]
    seen = set(core)
    for _ in range(10):
        front = {w for v in layers[-1] for w in neighbors(v)} - seen
        layers.append(front)
        seen |= front
    good = layers[-1]
    for front in reversed(layers[:-1]):
        live = {v for v in front if set(neighbors(v)) & good}
        assert live == front
        good = live
    return len(core), len(count), Counter(count.values()), box, {reflection(q) for q in core} == core


if __name__ == "__main__":
    first = analyze("sTsTTTsTstst")
    second = analyze("TsTststtttstsTsT")
    assert first == (13, 12, Counter({1: 9, 2: 3}), 5, False)
    assert second == (17, 15, Counter({1: 11, 2: 4}), 5, True)
    print(first)
    print(second)
