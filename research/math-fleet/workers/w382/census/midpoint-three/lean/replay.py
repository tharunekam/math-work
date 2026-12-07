"""Independently replay all physical leaves of the rank-18 and three-midpoint certificate."""
import collections
import itertools
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
words = json.loads((root / "catalogues.json").read_bytes())
suffix = set(words["suffix18"])
right = set(words["right21"])
assert len(suffix) == 1070 and len(right) == 1303
stats = collections.Counter()
hits = {"suffix": set(), "right": set()}
seen = {"suffix": set(), "extensions": set(), "opposites": set()}

def clean(n, w):
    return all(not (w & (w >> d) & (w >> (2*d)) & (w >> (3*d))) for d in range(1,(n-1)//3+1))

def physical_cap(n, limit, known, absent, mask, groups):
    assert not (mask >> n)
    unchecked = ((1 << n) - 1) & ~(absent | mask)
    while unchecked:
        bit = unchecked & -unchecked
        assert not clean(n, known | bit)
        unchecked ^= bit
    used = 0
    for sites in groups:
        assert sites and all(0 <= i < n for i in sites)
        assert len(set(sites)) == len(sites)
        support = sum(1 << i for i in sites)
        assert support & mask == support and used & support == 0
        assert not clean(n, known | support)
        used |= support
    assert mask.bit_count() <= limit + len(groups)

def validate(term, n, threshold, targets, on, off, family):
    tokens = re.findall(r"\.\w+|\d+|[()\[\],]", term)
    cursor = 0
    def take(expected=None):
        nonlocal cursor
        value = tokens[cursor]
        cursor += 1
        if expected is not None:
            assert value == expected, (cursor, value, expected)
        return value
    def descend(w, banned):
        take("(")
        kind = take()
        number = int(take())
        stats[family + kind] += 1
        if kind == ".fork":
            assert 0 <= number < n
            flag = 1 << number
            descend(w, banned | flag)
            descend(w | flag, banned)
        elif kind == ".hit":
            assert number in targets and number & w == number
            hits[family].add(number)
        else:
            assert kind == ".cap"
            groups = []
            take("[")
            while tokens[cursor] != "]":
                take("[")
                sites = [int(take())]
                while tokens[cursor] == ",":
                    take(",")
                    sites.append(int(take()))
                take("]")
                groups.append(sites)
                if tokens[cursor] == ",":
                    take(",")
            take("]")
            physical_cap(n, threshold - 1, w, banned, number, groups)
        take(")")
    descend(on, off)
    assert cursor == len(tokens)

for part in sorted(root.glob("SuffixRank18Part*.lean")):
    key = int(part.stem[-3:])
    matches = re.findall(r"^private def tree\d+ : Cert := (.+)$", part.read_text(), re.M)
    assert len(matches) == 1 and key not in seen["suffix"]
    seen["suffix"].add(key)
    validate(matches[0], 33, 18, suffix, key, 127 ^ key, "suffix")
for part in sorted(root.glob("SuffixExtensions*.lean")):
    for word, term in re.findall(r"^private def tree(\d+) : Cert := (.+)$",part.read_text(), re.M):
        w = int(word)
        assert w not in seen["extensions"]
        seen["extensions"].add(w)
        validate(term, 45, 21, right, w << 12, 0, "right")
for part in sorted(root.glob("MidpointOpposites*.lean")):
    for word, term in re.findall(r"^private def tree(\d+) : Cert := (.+)$",part.read_text(), re.M):
        w = int(word)
        assert w not in seen["opposites"]
        seen["opposites"].add(w)
        validate(term, 90, 41, set(), w << 45, (((1 << 45)-1)^w) << 45, "opposite")
        extensions = [i for i in range(45) if clean(45,w | (1 << i))]
        assert len(extensions) <= 21 or sum(i >= 12 for i in extensions) <= 18
assert seen["suffix"] == set(range(128)) and seen["extensions"] == suffix and seen["opposites"] == right
assert hits["suffix"] == suffix and hits["right"] == right
for u in suffix:
    assert u < 1 << 33 and u.bit_count() == 18 and clean(33,u)
for w in right:
    assert w < 1 << 45 and w.bit_count() == 21 and (w & 4095).bit_count() <= 3 and clean(45,w)
print(json.dumps({"source_roots":len(suffix),"right_roots":len(right),"steps":stats},sort_keys=True))
