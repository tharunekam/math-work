"""Assemble the finite geometric proof using a shared geometric clause pool for each group of cells."""
from pathlib import Path
import argparse,hashlib,json,lzma,math
p=argparse.ArgumentParser(description=__doc__)
for n in ['gated','trees','cores','statistics','out']:p.add_argument(n,type=Path)
a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
data=json.loads(a.statistics.read_bytes());width=data['group'];groups=data['groups']
assert groups==(1899+width-1)//width and data['total']['pairs']==1899 and data['total']['worlds']==17329
reference=lzma.decompress(a.gated.read_bytes()).decode()
assert hashlib.sha256(reference.encode()).hexdigest()=='f4c3aa38d563168902f7aceaa08ba184768eb48cddba2b28ab4546737ed97100'
here=Path(__file__).parent;clean=lambda s:'\n'.join(l for l in s.splitlines() if not l.startswith(('import ','#print axioms ')))+'\n'
def cut(s,first,last):return s[s.index(first):s.index(last,s.index(first))]
listing=a.trees.read_text().splitlines();cores=[set(map(int,l.split())) for l in a.cores.read_text().splitlines()]
assert len(cores)==len(listing)==1899
atoms=sorted(set.union(*cores));assert len(atoms)==13211
ids={v:i for i,v in enumerate(atoms)}
def pack(words,w):
    return sum(v<<(w*i) for i,v in enumerate(words))
def array(xs):return '#['+','.join(hex(v) if v>16 else str(v) for v in xs)+']'
def entries(name,items,k):
    pages=[items[i:i+k] for i in range(0,len(items),k)]
    return ''.join(f'private def {name}{j} : Array Nat := {array(seg)}\n' for j,seg in enumerate(pages))+f'def {name}Data : Array (Array Nat) := #['+','.join(name+str(j) for j in range(len(pages)))+']\n'
keys=[];plans=[]
for l in listing:
    n,m,_,_,*steps=l.split();keys.append(int(n[1:])+512*int(m[1:]))
    z=1
    for step in reversed(list(map(int,steps))):
        if step:
            z=(z<<13)|1|((abs(step)-1)<<2)|(2*(step<0))
        else:z<<=1
    plans.append(z)
def mask_items(pool,k=256):
    ws=[0]*((max(pool,default=0)+k)//k)
    for x in pool:ws[x//k]|=1<<(x%k)
    return ws
pool=mask_items(set(atoms));local=[]
for j in range(groups):
    gp=set.union(*cores[j*width:min((j+1)*width,len(cores))])
    assert len(gp)==data['runs'][j]['distinct_clauses']
    local.append(mask_items({ids[r] for r in gp}))
s=cut(reference,'import ','namespace W40PairMask')
s+=cut(reference,'namespace W40PairData','namespace W40ExactData')
s+=cut(reference,'namespace W40FullPairs','def record :=')
s+=f'def keyPages : Array Nat := {array([pack(keys[i:i+16],18) for i in range(0,1899,16)])}\ndef record (i : Nat) := (((keyPages[i/16]?).getD 0) >>> (18*(i%16))) % 262144\nend W40FullPairs\n'
s+=cut(reference,'namespace W40GuardedRows','namespace W40BoardCodec')
s+=clean((here/'Shared.lean').read_text())+clean((here/'SharedGeometry.lean').read_text())
s+='namespace W40Joint\nopen W40PackedBoard W40PairData W40FullPairs W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection\n'
s+=entries('tape',plans,24)
s+=f'def unionMask : Array Nat := {array(pool)}\n'
for j,ws in enumerate(local):s+=f'private def cellMask{j} : Array Nat := {array(ws)}\n'
s+='def cellMasks := #['+','.join('cellMask'+str(j) for j in range(groups))+']\n'
s+='def rounds : Array Nat := '+array([r['passes'] for r in data['runs']])+'\n'
s+='''
def parse : Nat → Nat → Option (W40PackedBoard.Tree × Nat)
  | 0,_ => none
  | n+1,z =>
    if !z.testBit 0 then some (.leaf,z>>>1) else do
      let (a,v) ← parse n (z>>>13)
      let (b,w) ← parse n v
      let k := (z>>>2)%2048
      return (if z.testBit 1 then .split k b a else .split k a b,w)

def treeAt (i : Nat) : W40PackedBoard.Tree :=
  let z := (((tapeData[i/24]?).getD #[])[i%24]?).getD 2
  ((parse (z.log2+1) z).map Prod.fst).getD .leaf
def regionAt (i : Nat) := region (cube (left (record i))) (cube (right (record i))) (treeAt i)

def bits (offset : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w =>
    if w=0 then [] else
    let rest := w &&& (w-1)
    (offset+(w ^^^ rest).log2)::bits offset n rest

def numbers (m : Array Nat) := (List.range m.size).flatMap fun j => bits (256*j) 256 ((m[j]?).getD 0)
def globalIds := (numbers unionMask).toArray
def pool (j : Nat) := (numbers ((cellMasks[j]?).getD #[])).map fun q => (globalIds[q]?).getD 0
'''
s+=f'''
def members (j : Nat) := (List.range (min {width} (1899-{width}*j))).map fun k => regionAt ({width}*j+k)
def test (j : Nat) := W40SharedWorlds.check (members j) ((pool j).map rule) 1040 ((rounds[j]?).getD 0)
def Passed : Prop := ∀ j : Nat, j < {groups} → test j = true

theorem inGroup (i : Nat) (hi : i<1899) : regionAt i ∈ members (i/{width}) := by
  apply List.mem_map.mpr
  refine ⟨i%{width},List.mem_range.mpr (by omega),?_⟩
  congr 1
  omega
end W40Joint
namespace W40FullPairs
open W40Coloring W40Reflection W40PairData
abbrev Passed := W40Joint.Passed
theorem pair_target {{i : Nat}} (low : i < 1899) (passes : Passed) {{h : Coloring}}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) :
    Target h := W40SharedGeometry.target (t := W40Joint.treeAt i) _ _ _ _ (W40Joint.inGroup i low) (passes (i/{width}) (by omega)) hp hq
end W40FullPairs
'''
route=next(l for l in reference.splitlines() if l.startswith('def routes : Array Nat'))
cover=cut(reference,'namespace W40FullCover','namespace W40FullPairs\nprivate theorem take_cons').replace('def routes := W40ExactData.routes',route)
# The compact outer cover is the original canonical proof on the new pair_target theorem.
prefix=s
s+=cover
s+='namespace W40Joint\n'
for j in range(groups):
 s+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef pass{j} : PLift (test {j} = true) := ⟨by decide +kernel⟩\n'
s+='''private theorem cons_yes {p : Nat → Bool} {x : Nat} {xs : List Nat} (h : p x = true) (t : xs.all p = true) :
    (x::xs).all p = true := by simp only [List.all_cons,h,t,Bool.and_self]
set_option maxRecDepth 16384 in
theorem passed : Passed := by
  intro j lo
  have all : (List.range '''+str(groups)+''').all test = true := '''+''.join(f'(cons_yes pass{j}.down ' for j in range(groups))+'rfl'+')'*groups+'''
  exact List.all_eq_true.mp all j (List.mem_range.mpr lo)
end W40Joint
'''
s+='theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40FullCover.exactTarget W40Joint.passed\n'
(out/'Full.lean').write_text(s);(out/'Common.lean').write_text('import Init\n'+prefix.split('\n',1)[1])
meta={'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'groups':groups,'width':width,'worlds':17329,'global_rows':len(atoms),'single_file_cap':524288}
(out/'source.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta)
