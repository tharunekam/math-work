"""Check each of the original 150 row decisions independently with bounded kernel memory."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument("outer",type=Path);p.add_argument("out",type=Path);a=p.parse_args();s=a.outer.read_text();w=a.out
rows=[list(map(int,x.split(','))) for _,x in re.findall(r'def nodes(\d+) : List Nat := \[([0-9,]+)\]',s)]
assert len(rows)==15 and all(len(rs)==10 for rs in rows)
pre='namespace W40FullCover\nopen W40Coloring W40Reflection W40PairData W40FullPairs\n'
for g,rs in enumerate(rows):
 name='RetimedLight'+str(g);t='import RetimedCoverLogic\n'+pre
 for k,i in enumerate(rs):
  for h,fn in [('lv','genuine'),('lf','rowFast')]:
   t+=f'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ndef {h}{g}x{k} : PLift ({fn} {i} = true) := ⟨by decide +kernel⟩\n'
 t+='private theorem consTrue {p : Nat → Bool} {a : Nat} {bs : List Nat} (a0 : p a = true) (as0 : bs.all p = true) : (a::bs).all p = true := by simp only [List.all_cons,a0,as0,Bool.and_self]\n'
 for h,fn,n in [('lv','genuine','g'),('lf','rowFast','f')]:
  val=''.join(f'(consTrue {h}{g}x{k}.down ' for k in range(10))+'rfl'+')'*10
  t+=f'def {n}{g} : PLift (nodes{g}.all {fn} = true) := ⟨{val}⟩\n'
 t+=f'end W40FullCover\n#print axioms W40FullCover.g{g}\n#print axioms W40FullCover.f{g}\n';(w/(name+'.lean')).write_text(t)
old=(w/'RetimedCoverVerified.lean').read_text();(w/'RetimedLightVerified.lean').write_text(old.replace('import RetimedCoverRows','import RetimedLight'))
