"""Independently replay every actual rule in the ordinal-indexed sparse W47 candidate.

Given the emitted Lean file, this reader reconstructs the prefix wheel directly from
the five embedded masks and scans every occupied bit in the twenty literal tail bases.
It decodes each sparse row header, physically XORs out every supplied position, and checks each actual denominator witness before accepting the row.
"""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

source = Path(sys.argv[1]).read_bytes()
s = source.decode()

def tagged_number(name):
    return int(re.search(r"def " + name + r" : ℕ := (\d+)", s).group(1))

def masks(name):
    body = re.search(r"def " + name + r" : List \(ℕ × ℕ\) := \[([^\n]*)\]", s).group(1)
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", body)]

def literal_bank(name):
    body = re.search(r"private def " + name + r" : Array ℕ := #\[([^\n]*)\]", s).group(1)
    return [int(v, 16) for v in body.split(",")]

def field(words, bits, position):
    offset = position % 32 * bits
    return (words[position//32] >> offset) & ((1 << bits) - 1)

crt_rows = [1]
step = 278460
head = masks("headMasks")
for q, mask in head:
    crt_rows = [r+t*step for r in crt_rows for t in range(q) if mask >> ((r+t*step)%q) & 1]
    step *= q
assert step == tagged_number("stride") and len(crt_rows) == len(set(crt_rows)) == 22950
bound = tagged_number("bound")
width = tagged_number("width")
bases = []
for q, mask in masks("tailMasks"):
    match = re.search(r"def pat" + str(q) + r" : BasisPattern := ⟨(\d+),0x([a-f0-9]+),(\d+),\s*0x([a-f0-9]+)⟩", s)
    assert match and int(match[1]) == q and int(match[2],16) == mask
    inv, tape = int(match[3]), int(match[4],16)
    assert step*inv % q == 1
    for i in range(width+q):
        assert (tape >> i) & 1 == (mask >> ((step*i)%q)) & 1
    bases.append((q, inv, tape))
blocks, entries, families = map(literal_bank, ("rowBlocks", "positionWitness", "witnessWords"))
points, used, occupied, indices, zero, nonempty = [], set(), set(), set(), 0, 0
histogram = {}
all_ordinals = set()
radices = [[u for u in range(q) if bits >> u & 1] for q,bits in head]
expected_starts, observed_counts = {}, {}
for r in sorted(crt_rows):
    z = 0
    for (q, bits), allowed in zip(head, radices):
        rank = allowed.index(r%q)
        z = z*len(allowed)+rank
    assert z not in all_ordinals
    all_ordinals.add(z)
    block = blocks[z//64]
    base = block%16384
    counts = block>>14
    start = base + sum((counts>>(3*j))&7 for j in range(z%64))
    expected_starts[z] = start
    count = (counts>>(3*(z%64)))&7
    observed_counts[z] = count
    cap = (1 << ((bound-r)//step+1))-1
    for q, inv, tape in bases:
        cap &= tape >> ((r*inv)%q)
    assert count == cap.bit_count()
    if cap == 0:
        continue
    nonempty += 1
    occupied.add(z)
    histogram[count] = histogram.get(count,0)+1
    assert 1 <= count <= 6
    for i in range(start,start+count):
        assert i not in indices
        indices.add(i)
        pair = field(entries,25,i)
        t, index = pair%16384, pair>>14
        assert cap>>t & 1
        cap ^= 1 << t
        n = r+step*t
        if n == 1:
            zero+=1
            continue
        assert 1 < n <= bound and n % 278460 == 1
        used.add(index)
        word = field(families, 30, index)
        a, b, c = word%1024, (word>>10)%2048, word>>21
        modulus = 5*a*b*c-1
        assert min(a,b,c)>0 and modulus>108
        assert 108*5*b*b*c <= (modulus-108)*2241206
        assert (a*n+b) % modulus == 0
        quotient = (a*n+b) // modulus
        x = b*c*quotient
        assert n<5*x and 3*x<=n and 108*(5*x-n)<=n
        assert x%b==0 and x%quotient==0 and (b+quotient)%(5*x-n)==0
        points.append(n)
    assert cap==0
assert all_ordinals == set(range(22950)) and len(blocks)==359
cursor=0
for z in range(22950):
    assert expected_starts[z]==cursor
    cursor+=observed_counts[z]
assert cursor==15827 and set(range(cursor))==indices and len(occupied)==11442
assert len(crt_rows)==22950 and nonempty==11442 and zero==1
assert len(points)==len(set(points))==15826 and len(used)==1153
digest = sha256("".join(f"{v}\n" for v in sorted(points)).encode()).hexdigest()
print(json.dumps(dict(candidateBytes=len(source), candidateSHA256=sha256(source).hexdigest(),
    bound=bound, crtModulus=step, rows=len(crt_rows), periodicMasks=len(bases),
    mixedRadices=list(map(len,radices)), blocks=len(blocks), fixedIterationBound=6,
    nonemptyRows=nonempty, rowLengthHistogram=histogram, unitPoint=zero, verifiedPositivePoints=len(points),
    distinctCheckedWitnesses=len(used), minimum=min(points), maximum=max(points),
    sortedNonunitPointSHA256=digest),indent=2))
