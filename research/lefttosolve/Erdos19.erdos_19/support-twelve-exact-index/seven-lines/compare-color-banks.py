"""Check the older 49-entry Lean file against the 48 independently generated models."""
import itertools
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

directory = Path(__file__).resolve().parent
donor = Path(sys.argv[1]) if len(sys.argv) > 1 else (
    directory.parents[1] / "full-support-census/sharp/exact/kernel-285/E19Packed.lean"
)
text = donor.read_text()
literals = re.findall(r"\(\[([0-9,]+)\],0x([0-9a-f]+)\)", text)
older = [(tuple(map(int, masks.split(","))), int(code, 16)) for masks, code in literals]
assert len(older) == 49
models = list(map(tuple, json.loads((directory / "models-7.json").read_bytes())))
alternative = [(tuple(masks), code) for masks, code in
               json.loads((directory / "rank-seven-color-bank.json").read_bytes())]
assert models == [masks for masks, _ in alternative]
indices = {masks: i for i, (masks, _) in enumerate(older)}
order = [indices[masks] for masks in models]
assert sorted(order) == list(range(1, 49)) and len(older[0][0]) == 6

def full_keys(masks):
    keys = list(masks)
    for i in range(13):
        for j in range(i):
            pair = (1 << i) | (1 << j)
            if all(mask & pair != pair for mask in masks):
                keys.append(pair)
    assert len(keys) == len(set(keys))
    return keys

def sorted_to_packed(masks, digits):
    keys = full_keys(masks)
    assert len(digits) == len(keys)
    by_mask = dict(zip(sorted(keys), digits, strict=True))
    return int("".join(by_mask[m] for m in reversed(keys)), 16)

def color_check(masks, code):
    keys = full_keys(masks)
    assigned = [0] * 12
    for block in keys:
        color = code % 16
        code //= 16
        assert color < 12 and assigned[color] & block == 0
        assigned[color] |= block
    assert code == 0
    assert sum(block & (1 << 12) != 0 for block in keys) == 12
    return len(keys)

def orbit(masks):
    def columns(lines):
        return tuple(sorted(sum((1 << j) for j, line in enumerate(lines) if line & (1 << p))
                            for p in range(12)))
    lost_pairs = [(a, b) for a, b in itertools.combinations(masks, 2) if a & b == 0]
    [peel] = [line for line in masks if all(line in pair for pair in lost_pairs)]
    core = tuple(line for line in masks if line != peel)
    base = columns((*core, peel))
    kernel = math.prod(math.factorial(n) for n in Counter(base).values())
    line_orders = sum(columns((*ordered, peel)) == base for ordered in itertools.permutations(core))
    stabilizer = line_orders * kernel
    return stabilizer, math.factorial(12) // stabilizer

partition = json.loads((directory / "seven-twelve-partition.json").read_bytes())
count = 0
for i, (masks, code) in enumerate(alternative):
    recorded, old_code = older[order[i]]
    assert masks == recorded
    a = color_check(masks, sorted_to_packed(masks, code))
    assert a == color_check(masks, old_code)
    row = partition["orbitSizes"][i]
    assert orbit(masks) == (row["automorphismOrder"], row["labelledPointFamilies"])
    count += a

assert count == 2660
print(json.dumps(dict(models=len(models), assignmentsPerBank=count, donorIndices=order,
                      labelledOnDistinguishedSupport=partition["labelledFamiliesOnNamedSupport"])))
