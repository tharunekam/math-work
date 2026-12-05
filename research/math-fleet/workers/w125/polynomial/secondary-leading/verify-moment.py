"""Exact second-moment upper bound for inverse decimal-difference paths.

Rows index unordered digit pairs of the same parity. Successor counts retain
their ordered multiplicities, even if two ordered pairs have the same row.
All inequalities in the certificate use Python integers.
"""

states = [(i, j) for i in range(10) for j in range(i, 10) if (i - j) % 2 == 0]
index = {pair: row for row, pair in enumerate(states)}
transitions = []
for i, j in states:
    destinations = []
    for a in range(10):
        for b in range(10):
            if abs(i - a) == abs(j - b):
                destinations.append(index[tuple(sorted((a, b)))])
    transitions.append(destinations)


def apply(vector):
    return [sum(vector[destination] for destination in row) for row in transitions]


vector = [1] * len(states)
for _ in range(18):
    vector = apply(vector)
next_vector = apply(vector)
assert len(states) == 30
assert all(value > 0 for value in vector)
margins = [323 * value - 25 * successor for value, successor in zip(vector, next_vector)]
assert min(margins) >= 0
print("states:", len(states))
print("positive vector:", vector)
print("minimum exact margin of 323*v - 25*T*v:", min(margins))
print("upper bound on growth: 323/25")
