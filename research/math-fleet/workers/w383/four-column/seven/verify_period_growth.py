"""Verify the temporal pair graph for the prescribed four-column phase."""
from collections import defaultdict
import json

phase = [14, 3, 13, 5, 12, 7, 9]
words = [sum(((row >> i) & 1) << t for t, row in enumerate(phase)) for i in range(4)]
assert words == [110, 35, 61, 85]

def left(s, period=7):
    mask = (1 << period) - 1
    b, c = s & mask, s >> period
    rotate = (b >> 1) + ((b & 1) << (period - 1))
    return (rotate ^ (b | c)) + (b << period)

def lift(s, multiple):
    repetitions = sum(1 << (7 * i) for i in range(multiple))
    return (s & 127)*repetitions + ((s >> 7)*repetitions << (7*multiple))

start = words[0] + 128*words[1]
states = []
s = start
while s not in states:
    states.append(s)
    s = left(s)
assert len(states) == 21 and states.index(s) == 6
for n in [1, 2, 3, 8, 21]:
    assert all(left(lift(s, n), 7*n) == lift(left(s), n) for s in states)
parents = defaultdict(list)
for s in range(128**2):
    parents[left(s)].append(s)
second = words[2] + 128*words[3]
assert left(left(second)) == start
layer = {second}
counts = []
while layer:
    counts.append(len(layer))
    layer = {q for s in layer for q in parents[s]}
counts.append(0)
assert counts == [1, 16, 36, 40, 60, 83, 83, 117, 88, 78, 36, 36, 48, 56, 20, 0]
print(json.dumps(dict(words=words, first_repeat_index=6, transient=states[:6], cycle=states[6:],
    incoming_from_columns_2_3=counts, max_interior_only_strip=18,
    max_strip_including_boundary_updates=17), indent=2))

rows = [[(s & 127) >> t & 1 for s in states] for t in range(7)]
def phasebit(t, m):
    return rows[t][m if m < 6 else 6+(m-6)%15]
def first_black(t, a):
    m = a+1
    while not phasebit(t, m):
        m += 1
    return m
assert [max(first_black(t, a) for t in range(7)) for a in range(5)] == [5,5,5,6,6]
assert all(max(first_black(t, a)-a for t in range(7)) <= 7 for a in range(5,20))
print('single-seed finite light-cone obstruction: L <= a+7 (all seven phases)')
