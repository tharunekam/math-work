"""Independent integer and temporal checks for the freely coded sponsor gap words."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sponsor = Path(sys.argv[1]) / "lean/Ruliology/CellularAutomata"
def named_words(module, definition):
    text = (sponsor / (module + ".lean")).read_text()
    tail = text.split("def " + definition, 1)[1]
    match = re.search(r"\(\s*(\[\[[\s\S]+?\]\])\s*:\s*List", tail)
    assert match
    return json.loads(match[1])

ordinary = "Rule30PeriodTwoExclusions"
quint = "Rule30PeriodTwoQuintupleExclusions"
forbidden = sum((named_words(m, f) for m,f in [
    (ordinary,"fiveExcludedGapWords"),
    (quint,"nineExcludedQuintuples"),
    (quint,"nineExcludedSextuples"),
    ("Rule30PeriodTwoGE6Exclusions","sevenGE6FrontierGapWords"),
    ("Rule30PeriodTwoPure35Exclusions","pure35FrontierGapWords"),
]), [])
assert len({tuple(w) for w in forbidden}) == 38

def kick(bit, r):
    return r in (0,16,26,10 if bit else 6)

def trace(bits, length):
    return [int(not kick(bits(t//36),t%36)) for t in range(length)]

def forward(n, length):
    out = []
    for _ in range(length):
        out.append(n&1)
        n = (n>>1) ^ (n | n<<1)
    return out

def invert(w):
    if not w:
        return 0
    col = sum(x<<i for i,x in enumerate(w))
    prev = 0
    initial = 0
    for j in range(len(w)):
        initial |= (col&1)<<j
        prev,col = col,(col>>1) ^ (col|prev)
    return initial

checks = 0
for r in range(18):
    for c in range(16):
        for w in forbidden:
            pattern = "".join("1"+"0"*(g-1) for g in w)+"1"
            samples = "".join("1" if kick((c>>((r+i)//18))&1,2*((r+i)%18)) else "0"
                              for i in range(len(pattern)))
            assert samples != pattern
            checks += 1

witnesses = set()
for c in range(256):
    read = lambda j: (c>>j)&1
    t = trace(read,36*8)
    x = invert(t)
    assert forward(x,len(t)) == t
    assert all(t[36*j+6] == read(j) for j in range(8))
    witnesses.add(x)
assert len(witnesses) == 256

opposite = [1-forward(n,108*n+7)[-1] for n in range(33)]
def guarded(bits,j):
    q,r = divmod(j,3)
    if r==0:
        return opposite[q]
    if r==1:
        return int(q>0 and (q&(q-1))==0)
    return bits(q)

bounded = set()
for c in range(64):
    read = lambda j: (c>>j)&1
    t = trace(lambda i: guarded(read,i),108*6)
    x = invert(t)
    assert forward(x,len(t)) == t
    assert all(t[108*j+78] == read(j) for j in range(6))
    bounded.add(x)
assert len(bounded) == 64
for n in range(33):
    assert int(not kick(guarded(lambda j:0,3*n),6)) == opposite[n]
    assert opposite[n] != forward(n,108*n+7)[-1]
raw = ",".join(str(x) for x in sorted(witnesses|bounded)).encode()
print(json.dumps({"unique_forbidden_words":len(forbidden),"phase_context_checks":checks,
    "independent_288_tick_seeds":len(witnesses),"independent_648_tick_guarded_seeds":len(bounded),
    "forced_opposite_seed_count":len(opposite),"seed_ensemble_sha256":sha256(raw).hexdigest()},indent=2))
