"""Decode the exact submitted Lean numerals, validate the geometry, replay its own RUP rows."""
from pathlib import Path
from itertools import combinations
import hashlib
import json
import re
import sys
if not __debug__:
    raise RuntimeError('Run with Python assertions enabled')
if len(sys.argv) != 2:
    raise SystemExit('Usage: python replay.py /path/to/candidate.lean')
candidate = Path(sys.argv[1])
s = candidate.read_text()

def arr(name):
    return [int(x, 0) for x in re.search('^def ' + name + ' : Array Nat := #\\[([^\\n]*)\\]$', s, re.M)[1].split(',') if x]

def table(k):
    arrays = [(int(i), a) for i, a in re.findall('^def ' + k + '(\\d+) : Array Nat := #\\[([^\\n]*)\\]$', s, re.M)]
    assert [i for i, _ in arrays] == list(range(len(arrays)))
    result = []
    for _, a in arrays:
        result.extend((int(x, 0) for x in a.split(',') if x))
    return result

def unroll(v, width, fuel):
    result = []
    while v > 1 and fuel > 0:
        result.append(v % (1 << width))
        v >>= width
        fuel -= 1
    assert v == 1
    return result

def parse_encoding(key):
    import functools
    find = lambda pattern: re.search(pattern, s, re.S)
    fu, depth = map(int, find('(?:def db|def hints) [^\\n]*?' + key + 'Tokens (\\d+) [^\\n]*?' + key + 'Expand (\\d+)').groups())
    first = int(find('def ' + key + 'Expand[^\\n]*\\n.*?if t < (\\d+) then').group(1))
    width = int(find('let pair := ' + key + 'PairRead [^\\n]*?>>> \\((\\d+)').group(1)) // 2
    hi_width = int(find('def ' + key + 'Symbol.*?>>> \\((\\d+)').group(1))
    lowrad = int(find('let h := ' + key + 'Symbol.*?\\(h \\* (\\d+) \\+').group(1))
    width_lo = lowrad.bit_length() - 1
    assert lowrad == 1 << width_lo
    cuts = arr(key + 'Cut')
    offsets = arr(key + 'Offset')
    alph = table(key + 'Hi')
    dictionary = table(key + 'Pair')

    @functools.lru_cache(maxsize=None)
    def exp(k, dep):
        if k < first:
            return (k,)
        assert dep > 0
        j = k - first
        packed = dictionary[j // 16] >> 2 * width * (j % 16)
        lo = packed % (1 << width)
        hi = (packed >> width) % (1 << width)
        assert lo < k and hi < k
        return exp(lo, dep - 1) + exp(hi, dep - 1)
    rows = []
    for val in table(key):
        orig = []
        fuel = fu
        while val > 1:
            assert fuel > 0
            code = 0
            for n in range(1, len(cuts)):
                code = 2 * code + (val & 1)
                val //= 2
                if code < cuts[n]:
                    break
            else:
                raise ValueError('missing canonical Huffman symbol')
            j = code - offsets[n]
            assert j >= 0
            sym = (alph[j // 32] >> hi_width * (j % 32)) % (1 << hi_width)
            token = sym * lowrad + val % lowrad
            val //= lowrad
            orig.extend(exp(token, depth))
            fuel -= 1
        assert val == 1
        rows.append(orig)
    return rows
rows = parse_encoding('lit')
from functools import lru_cache
bf = re.search('def hints .*?reasonRead (?:\\(reasonGroup )?\\(i - (\\d+)\\)', s, re.S)
base = int(bf[1])
first = int(re.search('def setExpand.*?if t < (\\d+) then', s, re.S)[1])
w = int(re.search('let word := setPairRead.*?>>> \\((\\d+)\\*', s)[1]) // 2
levels = int(re.search('foldr \\(setExpand (\\d+)\\)', s)[1])
dictionary = table('setPair')

@lru_cache(maxsize=None)
def tree(t, d):
    if t < first:
        return (t,)
    assert d > 0
    ix = t - first
    word = dictionary[ix // 16] >> 2 * w * (ix % 16)
    a = word % (1 << w)
    b = (word >> w) % (1 << w)
    assert a < t and b < t
    return tree(a, d - 1) + tree(b, d - 1)

def unpack(word):
    k = word % 32
    m = (word >> 5) % 2048
    low = word >> 16
    high = low >> k * m
    out = []
    for i in range(m):
        assert high
        offset = (high & -high).bit_length() - 1
        out.append((offset - i << k) + low % (1 << k))
        low >>= k
        high &= high - 1
    assert high == 0 and out == sorted(set(out))
    return tuple((j for t in out for j in tree(t, levels)))
sets = [unpack(q) for q in table('reason')]
if 'def reasonGroup ' in s:
    assert 'filter (fun j => j < i)' in s
    gg = table('groupIndex')
    wid = int(re.search('def reasonGroup .*?>>> \\((\\d+)\\*', s)[1])
    ids = [(gg[j // 16] >> wid * (j % 16)) % (1 << wid) for j in range(len(rows) - base)]
else:
    ids = range(len(rows) - base)
learned = []
inspections = 0
for offset, g in enumerate(ids):
    i = base + offset
    mask = set(rows[i])
    h = []
    todo = [j for j in sets[g] if j < i]
    done = False
    while todo:
        before = len(mask)
        later = []
        for j in todo:
            inspections += 1
            free = [v for v in rows[j] if v not in mask]
            if not free:
                h.append(j)
                done = True
                break
            if len(free) == 1:
                if free[0] ^ 1 not in mask:
                    h.append(j)
                    mask.add(free[0] ^ 1)
            else:
                later.append(j)
        if done:
            break
        assert len(mask) > before, (i, len(todo))
        todo = later[::-1]
    assert done, i
    learned.append(h)
assert len(rows) == base + len(learned) and (not rows[-1])
physical = arr('physical')

def col(a, b, c):
    return 256 * a + 16 * b + c

def aux(t, a, b):
    return 4096 + 256 * t + 16 * a + b

def encode(c, b):
    return 2 * c + int(b)
legal = set()
for a, b, c, d in combinations(range(16), 4):
    seq = (col(a, b, c), col(a, b, d), col(a, c, d), col(b, c, d))
    for x, y, z in combinations(seq, 3):
        for bit in (0, 1):
            legal.add((encode(x, bit), encode(y, 1 - bit), encode(z, bit)))
for a, b, c, d, e in combinations(range(16), 5):
    legal.add(tuple((encode(x, 0) for x in (col(a, b, c), col(b, c, d), col(c, d, e)))))
for a, b, c, d, e, f in combinations(range(16), 6):
    legal.add(tuple((encode(x, 1) for x in (col(a, b, c), col(b, c, d), col(c, d, e), col(d, e, f)))))
for a, b in combinations(range(16), 2):
    legal.add((encode(aux(3, a, b), 0), encode(aux(2, a, b), 0)))
    legal.add((encode(aux(1, a, b), 0), encode(aux(4, a, b), 0)))
    for x in range(a + 1, b):
        legal.add((encode(col(a, x, b), 0), encode(aux(1, a, b), 1)))
    for x, y in combinations(range(a + 1, b), 2):
        for bit, tag in ((0, 3), (1, 2)):
            legal.add((encode(col(a, x, y), bit), encode(col(x, y, b), bit), encode(aux(tag, a, b), 1)))
    for x, y, z in combinations(range(a + 1, b), 3):
        legal.add((encode(col(a, x, y), 1), encode(col(x, y, z), 1), encode(col(y, z, b), 1), encode(aux(4, a, b), 1)))
units = [(6, 7, 8, True), (7, 8, 9, False), (6, 7, 9, False), (6, 8, 9, False), (4, 5, 6, False), (3, 4, 5, False), (7, 9, 10, True)]
actually = [(int(a), int(b), int(c), str(z) == 'true') for a, b, c, z in re.findall('\\(\\((\\d+),(\\d+),(\\d+)\\),(true|false)\\)', re.search('^def units : .*$', s, re.M)[0])]
assert units == actually
for a, b, c, z in units:
    legal.add((encode(col(a, b, c), z),))
assert len(legal) == 35751
for i, row in enumerate(rows[:base]):
    assert tuple((encode(physical[k // 2], k % 2) for k in row)) in legal, (i, row)
for i, hints in enumerate(learned, base):
    false = set(rows[i])
    for jn, j in enumerate(hints):
        assert 0 <= j < i
        assert all((lit ^ 1 not in false for lit in rows[j]))
        remain = [v for v in rows[j] if v not in false]
        if len(remain) == 0:
            assert jn + 1 == len(hints)
            break
        assert len(remain) == 1
        false.add(remain[0] ^ 1)
    else:
        raise ValueError(('no conflict', i))
report = dict(id=candidate.stem, file_bytes=candidate.stat().st_size, proof_sha256=hashlib.sha256(candidate.read_bytes()).hexdigest(), checker='replay.py', candidate_clause_inspections=inspections, scope='Exact submitted arrays, supplied geometric signs, geometry clause membership and full positive-hint RUP proof', all_geometric_clauses=len(legal), used_geometric_clauses=base, learned_rows=len(learned), checked_hint_references=sum((len(x) for x in learned)), ends_in_empty_clause=True)
print(json.dumps(report, indent=2))
