"""Reconstruct numeric support and singleton inputs from pinned worker files."""
import hashlib
import io
import itertools
import json
import math
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
INPUTS = {row["path"]:row["git_blob"] for row in json.loads((HERE/"source-git-blobs.json").read_text())}
V = [7,11,13,17,19,23,29,31]

def checked_bytes(path):
    raw = (SOURCE/path).read_bytes()
    digest = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if digest != INPUTS[path]:
        raise ValueError("Input blob mismatch: "+path)
    return raw

def read(path):
    return json.loads(checked_bytes(path))

R = {}
def record(S, mode, n):
    assert mode in (1,3) and isinstance(n,int) and n >= 0
    key = (tuple(S),mode)
    R[key] = min(R.get(key,n),n)

for k,values in read("fifteen-refinement/rank_inputs.json").items():
    caps = list(map(int,values.split(",")))
    sets = list(itertools.combinations(V,int(k)))
    assert len(caps) == 2*len(sets)
    for i,S in enumerate(sets):
        record(S,1,caps[2*i])
        record(S,3,caps[2*i+1])

count = 0
tests_seen = 0
for path in ("coupled-latest/raw/screen_rank_4_5.txt","rank-six/screen_rank_6.txt"):
    for line in checked_bytes(path).decode().splitlines():
        mask,m,J,tests,_,_,_,hits,*rest = map(int,line.split())
        S = [q for i,q in enumerate(V) if mask & (1<<i)]
        h = 2*m*math.prod(S)
        phi = math.prod(x-1 for x in S)
        assert hits == len(set(rest)) == len(rest)
        assert all(h < p <= h*J+1 and p%h==1 and p%5 in (1,4) for p in rest)
        scale = 1 if m==1 else 2
        budget = ((6943*phi+10000*2**len(S))*scale*16)//10000
        tail_cost = ((h*(J+1)+1)**16).bit_length()-1
        spent = sum((p**16).bit_length()-1 for p in rest)
        record(S,m,hits+(budget-spent)//tail_cost)
        count += 1
        tests_seen += tests
assert (count,tests_seen)==(308,78234406)

tables = [
    "fifteen-refinement/complete_pair_certs.json","rank-six/mixed_pair_cert_min.json",
    "coupled-latest/raw/triple_caps.json","coupled-latest/raw/pair20_caps.json",
    "next-level-hybrid/partial-order-caps.json","next-level-hybrid/rough-order-caps.json",
    "extended-21-22/extend-bounds.json","targeted-22-23/target-bounds.json",
    "targeted-22-23/target2-bounds.json","uniform-22-23/m1-bounds.json",
    "uniform-22-23/extra-bounds.json","uniform-22-23/large-bounds.json",
    "ecm-23-24/ecm-exact-caps.json","phase-triple-24-25/triple-target-caps.json",
    "distinct-triple-24-25/receipt.json","triple-bucket-24-25/run13-triple-caps.json",
    "triple-bucket-24-25/run14-triple-caps.json","exact-projected-split-24-25/run15-triple-caps.json",
    "extended-cutoff-24-25/run16-triple-caps.json","extended-cutoff-24-25/run16b-triple-caps.json",
]
for path in tables:
    data = read(path)
    rows = data if isinstance(data,list) else data.get("corrections",[])+data["rows"]
    for r in rows:
        record(r["S"],r["m"],next(r[k] for k in ("new","cap","bound") if k in r))

for S,m,_,n,_ in read("pair-factor-refinement/compact.json")["rows"]:
    record(S,m,n)
for S,m,n in [((7,13),3,2),((7,17),3,1),((13,17),1,2),((17,19),1,2),((13,23),1,5)]:
    record(S,m,n)
with tarfile.open(fileobj=io.BytesIO(checked_bytes("ecpp-uniform-23-24/evidence.tar.gz")),mode="r:gz") as archive:
    for row in json.load(archive.extractfile("complete-caps.json")):
        record(row["S"],row["m"],row["cap"])

stored = json.loads((HERE/"support-and-singletons.json").read_text())
maps = {(tuple(r["S"]),mode):r["mode"+str(mode)] for r in stored["support_caps"] for mode in (1,3)}
assert len(maps) == 476 and maps == R

single = {}
for row in read("hybrid-incidence/partial_incidence.json"):
    if len(row["S"]) != 1:
        continue
    q, = row["S"]
    for p,bases in enumerate(((0,3),(1,2,4,5))):
        single[f"{p},{q}"] = [max(sum(v[2][b][i] for v in row["rows"]) for b in bases) for i in (0,1)]
assert stored["singleton_loss"] == single

C = {}
for line in checked_bytes("coupled-orientation/orientation-counts.txt").decode().splitlines():
    q,b,c,*counts = map(int,line.split())
    assert len(counts)==25
    C[f"{q},{b},{c}"] = [[a,d] for a,d in itertools.product(range(5),repeat=2) if counts[5*a+d]]
assert C == stored["orientation"]

def grid(p,U,free,loss):
    T = [q for q in U if q not in free and q in ({7,13,19,23,29} if p==0 else {7,13,29})]
    by_q = dict(zip(T,loss,strict=True))
    return sum(math.prod((q*q-single[f"{p},{q}"][i] if q in free else q)
                         - (by_q.get(q,0)==i+1) for q in U) for i in (0,1))

n=0
for case in json.loads((SOURCE/"extended-cutoff-24-25/run16b-pair-split-census-0-14.json").read_bytes()):
    for record0 in case["records"]:
        for row in record0["rows"]:
            assert grid(record0["parity"],record0["U"],record0["free"],row["loss"]) == row["N"]
            n += 1
assert n == 62
assert grid(1,(7,11,13,19,23,29),(11,13,19,29),(0,)) == 1577669124710
print("Recovered 476 support bounds, 16 singleton rows, 11 orientation tables and 63 exact grid sizes.")
