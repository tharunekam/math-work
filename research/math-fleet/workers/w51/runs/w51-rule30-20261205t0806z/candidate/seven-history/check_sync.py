"""Audit eastern synchronization masks and singleton witnesses with exact integer rows."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re

parser = ArgumentParser()
parser.add_argument("--verify", type=Path, required=True)
folder = parser.parse_args().verify

def digits(word):
    return sum((b == "1") << n for n, b in enumerate(word))

def drive(word):
    traces = [set(range(64))]
    for character in word:
        following = set()
        for x in traces[-1]:
            for outside in (0, 1):
                old = [int(character)] + [(x >> i) & 1 for i in range(6)] + [outside]
                bits = [old[i - 1] ^ (old[i] or old[i + 1]) for i in range(1, 7)]
                following.add(sum(b << i for i, b in enumerate(bits)))
        traces.append(following)
    return traces

upper = (folder / "W51EasternSynchronization.lean").read_text()
mask_literals = [int(v, 16) for v in re.findall(r"0x([0-9a-f]+)", upper)]
words = ["111111110", "111111111", "00110000000000", "00110000000001"]
assert len(mask_literals) == len(words)
forced = {}
for word, claimed, width, value in zip(words, mask_literals, (2, 2, 3, 3), (3, 2, 5, 4)):
    trace = drive(word)
    masks = [sum(1 << v for v in step) for step in trace]
    assert sum(mask << (64 * i) for i, mask in enumerate(masks)) == claimed
    assert {x % (1 << width) for x in trace[-1]} == {value}
    forced[word] = value

src = (folder / "W51NineWitness.lean").read_text()
entries = int(re.search(r"private def entries : Nat := 0x([0-9a-f]+)", src)[1], 16)
rows = [1]
for _ in range(320):
    old = rows[-1]
    rows.append((old << 2) ^ ((old << 1) | old))
for w in range(512):
    colors = []
    for b in (0, 1):
        record = (entries >> (20 * (2 * w + b))) % 2**20
        A, J, value = record % 512, (record >> 9) % 512, record >> 18
        assert A + 9 <= 320 and abs(A - J) <= 32
        assert all((rows[A+i] >> (J+i)) & 1 == (w >> i) & 1 for i in range(9))
        assert (rows[A+9] >> (J+10)) & 3 == value
        colors.append(value)
    assert (colors[0] == colors[1]) == (w in (255, 511))

# Scan all width-14 histories in the singleton window in parallel across
# the 1,025 physical columns. The first bit in a driver word is its low bit.
radius, width, sites = 512, 14, 1025
first = [-1] * 2**width
completed = bytearray(2**width)
history = [0] * sites
found = 0
row = 1
window_mask = (1 << (sites + 3)) - 1
last = None
for t in range(30000):
    shift = t - radius
    window = (row >> shift if shift >= 0 else row << -shift) & window_mask
    for begin in range(0, sites, 24):
        chunk = window & 0xffffffff
        window >>= 24
        for i in range(begin, min(begin+24, sites)):
            w, z = history[i], (chunk >> 1) & 7
            if t >= width and not completed[w]:
                if first[w] == -1:
                    first[w] = z
                elif first[w] != z:
                    completed[w] = 1
                    found += 1
                    last = t
            history[i] = (w >> 1) | ((chunk & 1) << 13)
            chunk >>= 1
    if found == 2**width-2:
        break
    row = (row << 2) ^ ((row << 1) | row)
missing = [w for w, flag in enumerate(completed) if not flag]
assert missing == [12, 8204] and last == 29670
assert [first[w] for w in missing] == [5, 4]
print(json.dumps({"forced": forced, "width_two": {"length": 9, "histories": 512,
    "physical_witnesses_checked": 1024, "distinct_continuation_pairs": 510, "last_time": 320, "column_radius": 32},
    "width_three": {"length": 14, "histories": 16384, "distinct_continuation_pairs": found,
    "last_time": last, "column_radius": radius, "remaining_driver_codes": missing}}, sort_keys=True))
