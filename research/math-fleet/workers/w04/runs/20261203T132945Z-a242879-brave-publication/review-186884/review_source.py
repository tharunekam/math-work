"""Read-only mathematical replay for AlexZander-666's exact finite H1 submission; never invoke Lean."""
import collections
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/"fleet-w04/a242879-clean-head"
GIT=HERE.parent/"canonical.git"
C="f82de0cdeadff3745ab750c400192dcad3193eb4"
TARGET="proofs/oeis-a242879.R1.H1.lean"
raw=(HERE.parent/"foreign-186884.lean").read_bytes()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert len(raw)==8484 and sha(raw)=="b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153" and blob(raw)=="04022d235fc7559e64d61bbc5a103bf016fdb9e3"
def git_tree(path):
 lines=subprocess.check_output(["git","-C",str(GIT),"ls-tree",C,"--",path],text=True).splitlines()
 return None if not lines else lines[0].split()[2]
assert git_tree(TARGET)==blob(raw)
src=raw.decode();part=src.split("private def rows : List (ℕ × ℕ × ℕ) :=",1)[1].split("-- A composite",1)[0]
rows=[tuple(map(int,r)) for r in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)",part)]
assert re.fullmatch(r"[\[\],\s]*",re.sub(r"\(\s*\d+\s*,\s*\d+\s*,\s*\d+\s*\)","",part))
limit=max(132**2,max(q for _,q,_ in rows));prime=bytearray(b"\1")*(limit+1);prime[0]=prime[1]=0
for i in range(2,math.isqrt(limit)+1):
 if prime[i]:prime[i*i::i]=b"\0"*(((limit-i*i)//i)+1)
counts=[0]
for is_prime in prime:counts.append(counts[-1]+is_prime)
factorial=math.factorial(131)
assert all((math.gcd(i,factorial)==1)==bool(prime[i]) for i in range(132,132**2))
b=c=0
for m,q,r in rows:
 assert b<=q and prime[q] and prime[r] and 0<r<q and c+sum(prime[b:q])==m-1 and counts[q]==m-1 and m>0 and m*r%q==1
 b,c=q,m-1
vals={m for m,q,r in rows};assert len(vals)==len(rows)
mask=sum(1<<x for x in vals);sums=0
for x in vals:sums|=mask<<x
band=((1<<2997)-1)<<4;assert sums&band==band
examples={};multiplicity=collections.Counter()
for n in range(4,3001):
 good=sorted(x for x in vals if 0<x<n and n-x in vals);assert good
 multiplicity[len(good)]+=1
 if n in (4,5,1999,2999,3000):examples[n]=[good[0],n-good[0]]
paths=["tools/lint.py","tools/large_proofs.txt","tools/step-disproofs-enabled","reductions/oeis-a242879.R1.lean","statements/oeis-a242879.lean"]
paths.extend(str(p.relative_to(BASE)) for p in (BASE/"data").rglob("*") if p.is_file())
bound={}
for p in paths:
 item=BASE/p; oid=git_tree(p)
 if item.is_file():
  assert oid==blob(item.read_bytes());bound[p]=oid
 else:assert oid is None
with tempfile.TemporaryDirectory(dir=HERE) as t:
 work=Path(t)
 (work/"proofs").mkdir();(work/TARGET).write_bytes(raw)
 for dn in ("tools","data","reductions","statements"):(work/dn).symlink_to(BASE/dn,target_is_directory=True)
 proc=subprocess.run(["python3","-I","tools/lint.py",TARGET,"data/catalog.json"],cwd=work,capture_output=True,check=True,text=True)
 lint=json.loads(proc.stdout);assert lint["ok"] and lint["target"]=="OMA.R_oeis_a242879_R1.H1" and lint["theorem"]=="OMA.solution"
binding=[(k,git_tree(k)) for k in [TARGET,"tools/check.sh","tools/lint.py","reductions/oeis-a242879.R1.lean","statements/oeis-a242879.lean"]]
report={"scope":"Native source arithmetic and stock static lint only; no foreign proof compiled here and no remote mutation.",
 "source_credit":"AlexZander-666's independently submitted batch, reduction credit goldjoshua81-dev, foreign file lines 3–7","head":C,"path":TARGET,"mode":"100644","bytes":len(raw),"sha256":sha(raw),"git_blob":blob(raw),"tree_pins":dict(binding),
 "rows":len(rows),"distinct_positive_indices":len(vals),"index_range":[min(vals),max(vals)],"max_prime_modulus":max(q for _,q,_ in rows),"prime_test_bound_strict":132**2,
 "verified_math":["Eratosthenes sieve agrees with the factorial-gcd test at every integer in its strict interval.","At every row the incremental prime count and independent full prime count below q both equal m−1; q,r are prime, r<q and m*r mod q=1.","For every n from 4 through 3000 independently enumerated at least one x with 0<x<n and both x,n−x present. A separate bitset computation reproduced the whole 2,997-bit band."],"n_count":2997,"examples":examples,"minimum_witness_multiplicity":min(multiplicity),"maximum_witness_multiplicity":max(multiplicity),
 "lean_reading":{"42–60":"Any composite below 132² has least prime factor at most 131. The converse uses primality and 131<n.", "62–110":"Nat.count counts primes strictly below q; Nat.nth_count converts the zero-based m−1 index to the canonical pr m. The modular inverse prime r then witnesses canonical G m.",
 "112–126":"rows_checked uses ordinary decide +kernel, then every listed index is positive and satisfies G.","128–195":"Each set bit of the shifted sum mask decodes to x and n−x in the certified list; both indices positive implies x<n. band contains precisely n=4 through n=3000.","199–201":"OMA.solution has the literal canonical finite H1 type; H2 is not asserted."},
 "ordinary_kernel_guard_lines":[115,180],"canonical_static_gate":lint,"static_gate_file_pins":bound}
(HERE/"source-audit.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(len(rows), min(vals), max(vals), max(q for _,q,_ in rows), len(multiplicity),examples,lint["target"])
