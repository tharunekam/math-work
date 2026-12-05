"""Render exactly the bounded resolution subgraphs needed by the selected worst-case probes."""
from pathlib import Path
import struct,gzip,sys,json,hashlib
Q=Path(__file__).resolve().parent;N=Q.parent/'native';sys.path.insert(0,str(N))
from render import select
from reason_codec import trace
def main(mode,pol):
 rows,n,ng,_=trace(mode);sel=json.loads((Q/(mode+'-'+pol+'.json')).read_text());roots=[i for _,i in sel['top'][:3]];ca=set(sel['indices']);hs=[];at=0;v=memoryview(gzip.decompress((N/(mode+'-topo-order.bin.gz')).read_bytes()));
 while at<len(v):
  m=int.from_bytes(v[at:at+2],'little');at+=2;hs.append(struct.unpack_from('<'+'H'*m,v,at));at+=2*m
 used=set()
 def collect(i):
  if i in used:return
  used.add(i)
  for j in hs[i-n]:
   if j>=n and j not in ca:collect(j)
 for i in roots:collect(i)
 piv=[];reasons=[];size=0
 for i in sorted(used):
  h=list(reversed(hs[i-n]));cl=set(rows[h[0]]);vals=[]
  for j in h[1:]:
   matches=[k for k in rows[j] if k^1 in cl];assert len(matches)==1;p=matches[0];vals.append(p);cl=(cl|set(rows[j]))-{p,p^1}
  assert cl==set(rows[i]);w=0
  for p in reversed(vals):w=(w<<12)+p
  piv.append((i-n,hex(w)));reasons.append((i-n,'['+','.join(map(str,h))+']'));size+=len(h)
 job=Q/('scalar-'+mode+'-'+pol);job.mkdir(exist_ok=True)
 raw='import ScalarResolution\nimport Reasons\nimport CacheData\nimport Basis\nnamespace W386ScalarGround\nopen W386Resolution W386Scalar\n'
 raw+='def direct (q : Nat) := '+select(piv)+'\n'+'def selectedReasons (q : Nat) : List Nat := '+select(reasons)+'\n'
 raw+=f'''def top := 1+(1 <<< 1088)
def cell (fallback : Nat → Nat) (limit i : Nat) : Nat :=
  if i < limit then
    if i < {n} then pack 1088 (W386Basis.base i) else
      match W386Sparse.saved i with
      | some v => pack 1088 v
      | none => fallback i
  else top
def get (rs : Nat → List Nat) : Nat → Nat → Nat → Nat
  | 0 => cell (fun _ => top)
  | d+1 => cell (fun i => derive 1088 (get rs d i) (direct (i-{n})) (rs (i-{n})))
def good (rs : Nat → List Nat) (i : Nat) : Bool :=
    match W386Sparse.saved i with
    | none => true
    | some v => decide (pack 1088 v = derive 1088 (get rs {sel['depth']} i) (direct (i-{n})) (rs (i-{n})))
def compressed (j : Nat) := (W386Reasons.reasonLocal j).reverse
end W386ScalarGround
''';(job/'ScalarGround.lean').write_text(raw);print(mode,len(used),size,len(raw),roots,flush=True)
if __name__=='__main__':main(*sys.argv[1:])

