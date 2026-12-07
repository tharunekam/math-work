"""Independently replay all physical leaves of the rank-18 and three-midpoint certificate."""
import collections
import itertools
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
words = json.loads((root.parent / "lean" / "catalogues.json").read_bytes())
suffix = set(words["suffix18"])
right = set(words["right21"])
assert len(suffix) == 1070 and len(right) == 1303
stats = collections.Counter()
hits = {"sharp": set()}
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


winners = {int(w) for w in json.loads((root / "origin.json").read_bytes())["forty_point_boards"]}
assert len(winners) == 4
seen_words = set()
for part in sorted(root.glob("SharpOpposites*.lean")):
    for name, term in re.findall(r"^private def tree(\d+) : Cert := (.+)$", part.read_text(), re.M):
        w = int(name)
        assert w not in seen_words and w in right
        seen_words.add(w)
        validate(term, 90, 40, winners, w << 45, (((1 << 45)-1)^w) << 45, "sharp")
assert seen_words == right and hits["sharp"] == winners
for w in winners:
    assert w.bit_length() <= 90 and w.bit_count() == 40 and clean(90,w)
    assert (w >> 45).bit_count() == 21 and ((w >> 45) & 4095).bit_count() == 3
    for j in range(90):
        if not w & (1 << j):
            assert not clean(90,w | (1 << j))
assert sum(stats.values()) == 274665
print(json.dumps({"roots":len(seen_words),"winners":sorted(winners),"serialized_nodes":stats},sort_keys=True))
