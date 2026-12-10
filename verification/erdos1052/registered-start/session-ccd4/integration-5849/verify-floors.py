"""Independent finite arithmetic cross-check. All inputs are data files."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
from math import prod, isqrt
from hashlib import sha256
from itertools import product
from ast import literal_eval
import json, re, sys, tarfile

if not __debug__:
    raise RuntimeError("Enable Python assertions")
root = Path(sys.argv[1])  # path to the derived packet directory
manifest = json.loads((root / "registered-5849-inputs.json").read_bytes())
packet = root / "registered-5849-sources.tar.gz"
assert sha256(packet.read_bytes()).hexdigest() == manifest["archive_sha256"]
with tarfile.open(packet, "r:gz") as tar:
    sources = {m.name: tar.extractfile(m).read() for m in tar if m.isfile()}
assert len(sources)==len(manifest["modules"])==305
def read(name):
    raw = sources[name+".lean"]
    assert sha256(raw).hexdigest()==manifest["modules"][name], name
    return raw.decode()

counts = Counter()
def subsets(xs):
    for b in product((False,True),repeat=len(xs)):
        yield [x for x,keep in zip(xs,b) if keep]

def enumerate_slab(L,tags):
    # Enumerate all subset products and double the odd part until p >= L.
    for sub in subsets(tags):
        d = prod(sub)
        v = d
        while v < L:
            p1 = 2*v
            while p1 <= L:
                p1 *= 2
            p = p1 - 1
            if p < 2*L and p >= 2100 and p!=5849 and all(p1%q for q in [3,5,7,19]):
                yield (p,d)
            v *= 5849

retained = set()
floor_rows = {}
checked_blocks = Counter()
for i in range(122):
    label=f"{i:03}"
    f=read("Floor"+label)
    match=re.search(rf"theorem floors_{label} : checkedFloors 5849 (\d+) \(2\^53\) (\[[\d, ]*\]) es{label} (\[.*?\]) = true",f)
    assert match,label
    L,tags,want=int(match[1]),literal_eval(match[2]),literal_eval(match[3])
    assert tags==sorted(set(tags)) and all(q%2 for q in tags)
    rows=f.split("List (List Entry) := [\n",1)[1].split("\n]",1)[0].splitlines()
    assert len(rows)==6
    live=[]
    for j,r in enumerate(rows):
        entries=[tuple(map(int,c)) for c in re.findall(r"⟨(\d+),(\d+),(\d+)⟩",r)]
        assert r.strip().rstrip(",")=="["+", ".join(f"⟨{p},{d},{w}⟩" for p,d,w in entries)+"]",label
        assert list(enumerate_slab(L<<j,tags))==[(p,d) for p,d,w in entries],(label,j)
        slab=[]
        for p,d,w in entries:
            if w:
                assert 1<w<p and p%w==0,(label,j,p,w)
                counts["proper_divisors"]+=1
            else:
                assert all(pow(a,p-1,p)==1 for a in (2,3,5,7,11)),p
                counts["retained_fermat_tests"]+=5
                retained.add(p)
                slab.append((p,d))
                counts["retained_occurrences"]+=1
        live.extend(slab)
        if j==0:
            first=slab
        counts["slabs"]+=1
        counts["candidates"]+=len(entries)
    actual=[]
    for q in tags:
        charged=[p for p,d in live if d>1 and min(t for t in tags if d%t==0)==q]
        floor=max(L,2*q-1,min([64*L,2*q*min(L,2**53)-1]+charged))
        actual.append((q,floor))
        counts["tag_floors"]+=1
    assert actual==want,(label,actual,want)
    checked_blocks[(L,tuple(actual))] += 1
    floor_rows[label]=(L,tags,first)
    counts["floor_blocks"]+=1

# Every retained p in these six-slab blocks is small enough for exact trial division.
for p in sorted(retained):
    assert p%2 and all(p%d for d in range(3,isqrt(p)+1,2)),p
counts["distinct_primes_by_trial_division"]=len(retained)
counts["largest_retained_prime"]=max(retained)

for module in sorted(m for m in manifest["modules"] if re.fullmatch(r"Covered\d{3}",m)):
    f=read(module)
    matched=re.search(r"⟨(\d+),(\[[\d, ]*\]),⟨(\d+),(\d+)⟩⟩ \(es(\d+)\.getD 0 \[\]\) =\s*\((\[.*?\]) : List \(List Nat\)\)",f)
    assert matched,module
    L,tags,first=floor_rows[matched[5]]
    assert L==int(re.search(r"have slab : [^\n]+ = (\d+) := by",f)[1])
    assert tags==literal_eval(matched[2])
    expected=literal_eval(matched[6])
    result=[]
    for chosen in subsets(first):
        counts["first_slab_subsets"]+=1
        cost=prod(d for p,d in chosen)
        quotient,left=divmod(prod(tags),cost)
        if left:
            counts["rejected_costs"]+=1
            continue
        # Distinct prime tags make the residual tag set unique.
        keep=[t for t in tags if quotient%t==0]
        assert prod(keep)==quotient
        ratio=Fraction(int(matched[3]),int(matched[4]))
        for p,d in chosen:
            ratio*=Fraction(p+1,p)
        result.append([2*L,ratio.numerator,ratio.denominator,*sorted(keep+[p for p,d in chosen])])
    assert result==expected,(module,result,expected)
    counts["covered_choices"]+=len(result)
    counts["first_slab_blocks"]+=1
assert counts["first_slab_blocks"]==51
cfg=read("WitegPruneRow5849")
terms=literal_eval(re.search(r"def cfg : Header := ⟨5849,53,false,(\[[\d, ]+\])",cfg)[1])
# Match every floor to its actual numeric block, including multiplicity.
required_blocks = Counter()
for key in re.search(r"def levels : List Level := \[([^\]]+)\]", cfg)[1].split(","):
    raw = cfg.split("def "+key+" : Level := ",1)[1].split("\nprivate",1)[0]
    ex,_,blocks=literal_eval(raw.strip().replace("⟨","(").replace("⟩",")").replace("true","True").replace("false","False"))
    for floors,obs in blocks:
        required_blocks[(2**ex,tuple(floors))] += 1
assert required_blocks==checked_blocks
counts["row_block_bindings"]=sum(required_blocks.values())
catalog=read("WitegCatalog5849")
listed=[]
for start in range(0,100,10):
    cells=re.search(rf"private def cells{start} : List Witness := \[(.*?)\]",catalog)[1].split(",")
    assert len(cells)==60
    for j,cell in enumerate(cells):
        k,i=1+start+j//6,j%6
        n=2**k*5849**i-1
        if cell==".outside":
            assert n<2100 or n==5849
            counts["terminal_outside"]+=1
        elif cell==".listed":
            assert n in terms
            listed.append(n)
            counts["terminal_listed"]+=1
        else:
            w=int(re.fullmatch(r"\.divisor (\d+)",cell)[1])
            assert 1<w<n and n%w==0,(k,i,n,w)
            counts["terminal_divisors"]+=1
assert sorted(listed)==sorted(terms)
print(json.dumps(dict(counts),indent=2,sort_keys=True))

