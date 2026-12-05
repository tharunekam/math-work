"""Render bounded-depth memoized bitset resolution on the geometry-sorted W386 row numbering."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json,sys
Q=Path(__file__).resolve().parent;NATIVE=Q.parent/'native';sys.path.insert(0,str(NATIVE))
from reason_codec import trace
from render import table,packed
from memo_cut import rice

def choose(rows,n,parents,thresh,depth,limit):
    fan=Counter(j for h in parents for j in h if j>=n); cache=set();height={};cost={};worst=0; heavy=[]
    for b,h in enumerate(parents):
        i=b+n; learned=[j for j in h if j>=n]
        d=1+max((height[j] for j in learned),default=0)
        c=len(h)+sum(cost[j] for j in learned);worst=max(c,worst)
        if i<len(rows)-1 and (fan[i]>=thresh or d>depth or c>limit):cache.add(i);height[i]=cost[i]=0;heavy.append((c,i))
        else:height[i]=d;cost[i]=c
    return cache,worst,sorted(heavy,reverse=True)[:8]

def main(mode):
    rows,n,geom,hs=trace(mode)
    frontier=json.loads((NATIVE/('cache-cost-'+mode+'.json')).read_text())['frontier']
    pars=min((d for d in frontier if d['cached_bytes']<int(sys.argv[2] if len(sys.argv)>2 else '50000')),key=lambda d:d['total_proof_row_visits'])
    cache,worst,heavy=choose(rows,n,hs,pars['fan_min'],pars['max_depth'],pars['max_row_cost'])
    assert len(cache)==pars['caches']; d=pars['max_depth'];last=len(rows)-1
    bits=[];base=0
    for start in range(n,len(rows),64):
        m=sum((1<<j) for j in range(64) if start+j in cache);bits.append((base<<64)|m);base+=m.bit_count()
    assert base==len(cache)
    data=[rice(sorted(rows[i]),5) for i in sorted(cache)];mx=max(len(rows[i]) for i in cache)
    probes=[i for _,i in heavy[:3]]+sorted(cache)[::max(1,len(cache)//10)]+[max(cache)]
    out='import CachedResolution\nnamespace W386Sparse\nopen W386Resolution W386Resolution.Cached\n'+table('cacheDir',bits)+table('cacheMask',data)+f'''
def addLiteral (c : Clause) (l : Nat) : Clause :=
  let m := 1 <<< (l >>> 1)
  if l % 2 == 1 then ⟨c.pos ||| m,c.neg⟩ else ⟨c.pos,c.neg ||| m⟩
def readMask : Nat → Nat → Nat → Clause → Clause
  | 0, _, _, c => c
  | t+1, word, prev, c =>
    if word ≤ 1 then c else
    let q := (word ^^^ (word+1)).log2
    let s := word >>> (q+1)
    let l := prev+(q <<< 5)+(s &&& 31)
    readMask t (s >>> 5) l (addLiteral c l)
def count64 (raw : Nat) : Nat :=
  let x := raw-((raw >>> 1) &&& 0x5555555555555555)
  let y := (x &&& 0x3333333333333333)+((x >>> 2) &&& 0x3333333333333333)
  let z := (y+(y >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((z*0x0101010101010101) >>> 56) &&& 255
def saved (i : Nat) : Option Clause :=
  if i<{n} ∨ i≥{last} then none else
  let r := i-{n}
  let v := cacheDirRead (r >>> 6)
  let k := r &&& 63
  if !v.testBit k then none else
  let row := (v >>> 64)+count64 (v &&& ((1 <<< k)-1))
  some (readMask {mx} (cacheMaskRead row) 0 ⟨0,0⟩)
end W386Sparse
''';
    job=Q/('cache-'+mode+(('-'+sys.argv[2]) if len(sys.argv)>2 else ''));job.mkdir(exist_ok=True);p=job/'CacheData.lean';p.write_text(out)
    bot=table('lexPremise',[packed(row,12) for row in rows[geom:n]])
    use='import CacheData\nimport Reasons\nimport Sources\nnamespace W386Joined\nopen W386Resolution W386Sparse\n'+bot+f'''
def unlit : Nat → Nat → Nat → Clause → Clause
  | 0, _, _, acc => acc
  | t+1, w, sz, acc => if w≤1 then acc else
    unlit t (w >>> sz) sz (addLiteral acc (w % (1 <<< sz)))
def base (i : Nat) := if i < {geom} then
    (W386Source.sourceLiterals (W386Source.descriptor i)).foldl addLiteral ⟨0,0⟩
  else unlit 5 (lexPremiseRead (i-{geom})) 12 ⟨0,0⟩
def ctx : Input := ⟨{n},base,fun i => (W386Reasons.reasonLocal i).reverse⟩
def good (i : Nat) := W386Resolution.Cached.valid ctx saved {d} i
def last := W386Resolution.Cached.derived ctx saved {d} {last}
end W386Joined
'''
    (job/'Joined.lean').write_text(use)
    rec={'mode':mode,'depth':d,'cache':len(cache),'original_var_codes':True,'base':n,'geometric':geom,'learned':len(hs),'heavy':heavy,'selected':pars,'bytes':len(out.encode()),'data_sha256':sha256(out.encode()).hexdigest(),'join_bytes':len(use.encode()),'probes':probes,'last':last,'expected':{i:rows[i] for i in probes}}
    (job/'manifest.json').write_text(json.dumps(rec,indent=2)+'\n');print(mode,rec['cache'],rec['bytes'],rec['join_bytes'],flush=True)
if __name__=='__main__':main(sys.argv[1])

