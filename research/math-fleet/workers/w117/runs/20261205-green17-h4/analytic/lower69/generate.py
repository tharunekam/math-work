"""Construct one original 17-AP or a true red triple for every ordered four-red candidate."""
from pathlib import Path
from itertools import combinations
import hashlib,json,sys
out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
aps=[(a,d,{a+t*d for t in range(17)}) for d in range(1,5) for a in range(69-16*d)]
receipt={};allsol=[]
for x in range(17):
 coeff=0;n=0
 for y in range(x+1):
  for z in range(y+1):
   for w in range(z+1):
    R=(x,17+y,34+z,51+w)
    shape=13<=x<=16 and y==x and z+12==x and w==z
    triple=any(a+c==2*b for a,b,c in combinations(R,3))
    miss=next(((a,d) for a,d,s in aps if s.isdisjoint(R)),None)
    assert shape or triple or miss,(x,y,z,w)
    if not triple and miss is None:allsol.append(R);assert shape
    if shape or triple:tag=0
    else:a,d=miss;tag=4*a+d-1
    ix=y*(y+1)*(y+2)//6+z*(z+1)//2+w
    assert n==ix and tag<256
    coeff |= tag<<(8*n);n+=1
 m=f'Four69Part{x:02}';ns=f'P{x:02}'
 code=f'''import Four69Numbers

namespace Green17Four69.{ns}
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def tag (y z w : Nat) := (0x{coeff:x} >>> (8*(y*(y+1)*(y+2)/6+z*(z+1)/2+w))) % 256

theorem table : (List.range {x+1}).all (fun y => (List.range (y+1)).all fun z =>
    (List.range (z+1)).all fun w => Green17Four69.check {x} y z w (tag y z w))=true := by decide +kernel

theorem cert (y z w : Fin 17) (hy : y.val≤{x}) (hz : z.val≤y.val) (hw : w.val≤z.val) :
    Green17Four69.Good {x} y.val z.val w.val := by
  have a := List.all_eq_true.mp table y.val (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a z.val (List.mem_range.mpr (by omega))
  exact Green17Four69.of_check (List.all_eq_true.mp b w.val (List.mem_range.mpr (by omega)))

#print axioms cert
end Green17Four69.{ns}
'''
 (out/(m+'.lean')).write_text(code);receipt[m]={'ordered':n,'source_sha256':hashlib.sha256(code.encode()).hexdigest()}
assert sum(r['ordered'] for r in receipt.values())==4845 and allsol==[(i,i+17,i+22,i+39) for i in range(13,17)]
s='import Four69Base\n'+''.join(f'import Four69Part{i:02}\n' for i in range(17))+'\nnamespace Green17Four69\n\ntheorem verified : Verified := by\n  intro x y z w\n  by_cases h : x.val<y.val ∨ y.val<z.val ∨ z.val<w.val\n  · exact unordered x y z w h\n  have domain : '+' ∨ '.join(f'x.val={i}' for i in range(17))+' := by omega\n  rcases domain with '+'|'.join(['v']*17)+'\n'
for i in range(17):s+=f'  · rw [v]; exact P{i:02}.cert y z w (by omega) (by omega) (by omega)\n'
s+='\ntheorem classify (r : Nat → Bool) (free : Free r) (hit : Hit r) (cap : Green17Prefix204.count r 0 69≤4) :\n    ∃ t : Nat, 13≤t ∧ t≤16 ∧ ∀ i : Nat, i<69 → (r i=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39) :=\n  classify_of_verified verified r free hit cap\n\n#print axioms verified\n#print axioms classify\nend Green17Four69\n'
(out/'Four69All.lean').write_text(s)
(out/'four69-manifest.json').write_text(json.dumps({'total_ordered':4845,'original_candidate_tuples':17**4,'coordinate_unsorted_proof':'One actual empty 17-term consecutive run between adjacent selected reds.','four_solutions':allsol,'parts':receipt,'aggregate_source_sha256':hashlib.sha256(s.encode()).hexdigest()},indent=2)+'\n')
