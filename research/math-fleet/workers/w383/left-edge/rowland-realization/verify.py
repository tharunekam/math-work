"""Independent exact verification of the finite Rule 30 seeds and all computed words."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = json.loads((HERE / 'replay.json').read_text())

def evolve(row, mask):
    # Rule number 30 has output one on precisely neighbourhoods 001,010,011,100.
    left, middle, right = row * 4, row * 2, row
    return (((~left & ~middle & right) | (~left & middle & ~right) |
             (~left & middle & right) | (left & ~middle & ~right)) & mask)

def verify(seed, entry):
    width = entry['width']
    mask = (1 << width) - 1
    wanted = entry['first16ReturnFrom']
    row = seed & mask
    states = [None] * 16
    for t in range(wanted + 17):
        if t >= 16 and states[t % 16] == row:
            assert t - 16 == wanted, (width, wanted, t - 16)
            for col in entry['words']:
                word = ''.join(str((states[(wanted+i) % 16] >>
                                    (col['column']-1)) & 1) for i in range(16))
                assert word == col['word'] and word.count('1') == col['weight']
                rotations = [p for p in range(1,17) if word[p:]+word[:p] == word]
                assert rotations[0] == col['least']
            return
        states[t % 16] = row
        row = evolve(row, mask)
    raise AssertionError((width, wanted, 'missing full-prefix return'))

a = int((HERE / 'seed.hex').read_text().strip(), 16)
b = a ^ (1 << 53208)
assert a & 1 and b & 1 and a.bit_length() <= 53209 and b.bit_length() <= 53209
for s, record in zip((a,b), EXPECTED['early'], strict=True):
    verify(s, record)
for s, record in zip((a,b,1), EXPECTED['later'], strict=True):
    verify(s, record)
print("Five whole-prefix returns and their primitive cyclic words verified.")
