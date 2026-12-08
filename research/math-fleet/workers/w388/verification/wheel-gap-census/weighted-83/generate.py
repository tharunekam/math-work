"""Produce a group of ordinary kernel-checkable scoped-weight proofs per 3/5/7 choice."""
from pathlib import Path
import itertools,json
from replay import P,D
table=json.loads((D/'weights.json').read_text())
terms=lambda ps:'['+','.join(f'({i},{w})' for i,w in ps)+']'
outdir=D/'generated';outdir.mkdir(exist_ok=True)
allnames=[]
for aa,bb,cc in itertools.product(range(3),range(5),range(7)):
    mod=f'Capacity83_{aa}{bb}{cc}';allnames.append(mod)
    out=['prelude','import Weight83Scoped','set_option maxRecDepth 8192','namespace Wheel83','open WheelWeightedCover']
    for cc in [cc]:
        ds=(aa,bb,cc);code=''.join(map(str,ds))
        def rec(node,pts,rules,suffix):
            name='cert'+code+suffix;prev=[f'h{i}' for i in range(len(rules))]
            bound_names=[('_' if isinstance(node,list) and not eq and any(q==p and yes for q,_,yes in rules) else h) for h,(p,r,eq) in zip(prev,rules)]
            arg=' '.join(f'({h} : a {p} % {p} '+('=' if eq else '≠')+f' {r})' for h,(p,r,eq) in zip(bound_names,rules))
            prefix=f'theorem {name} (a : Nat → Nat) {arg} : ¬ Covered a := by'
            if isinstance(node,dict):
                p,r=node['p'],node['r'];left=rec(node['on'],[i for i in pts if i%p!=r],rules+[(p,r,True)],suffix+'t');right=rec(node['off'],pts,rules+[(p,r,False)],suffix+'f')
                out.extend([prefix,f'  by_cases h : a {p} % {p} = {r}',f'  · exact {left} a '+' '.join(prev)+' h',f'  · exact {right} a '+' '.join(prev)+' h']);return name
            xs=[(i,w) for i,w in zip(pts,node) if w>0];m=sum(w for i,w in xs);base=1<<m.bit_length()
            out.extend([f'private def {name}w : Points := {terms(xs)}',f'private theorem {name}size : mass {name}w < {base} := by decide'])
            limits=[];cross=[]
            for p in P:
                eqs=[(i,r) for i,(q,r,eq) in enumerate(rules) if q==p and eq]
                banned=[(i,r) for i,(q,r,eq) in enumerate(rules) if q==p and not eq]
                vals=[sum(w for i,w in xs if i%p==r) for r in range(p)]
                if eqs:
                    i,r=eqs[0];cap=vals[r];cross.append(f'  · change classMass {p} (a {p} % {p}) {name}w ≤ {cap}\n    rw [h{i}]\n    decide')
                elif banned:
                    cap=max(c for r,c in enumerate(vals) if r not in {s for _,s in banned})
                    blocked='['+','.join(str(s) for _,s in banned)+']';banname=f'{name}b{p}'
                    out.append(f'private theorem {banname} : allowedBound {name}w {p} {cap} {blocked} := by decide')
                    cross.append(f'  · apply applyAllowed {name}w {p} {cap} {blocked} a (by decide) {banname}\n    simp only [List.mem_cons, List.not_mem_nil, or_false]\n    omega')
                else:
                    cap=max(vals);packed=sum(v*base**r for r,v in enumerate(vals));capname=f'{name}c{p}'
                    out.append(f'private theorem {capname} : commonBound {name}w ({p},{cap}) :=\n  commonBound_of_packed {name}w {p} {cap} {base} {packed} (by decide) {name}size (by decide) (by decide)')
                    cross.append(f'  · exact applyCommon {name}w {p} {cap} a {capname}')
                limits.append((p,cap))
            assert sum(v for _,v in limits)<m
            bounds=name+'v'
            out.extend([f'private def {bounds} : List (Nat × Nat) := {terms(limits)}',prefix,f'  apply scopedExcludes {name}w {bounds} a (by decide) rfl (by decide)',f'  intro z hz\n  simp only [{bounds}, List.mem_cons, List.not_mem_nil, or_false] at hz','  rcases hz with '+' | '.join('rfl' for _ in P),*cross])
            return name
        root=rec(table[code],[i for i in range(1,109) if all(i%p!=r for p,r in zip(P,ds))],[(p,r,True) for p,r in zip(P,ds)],'')
        out.append('#print axioms '+root)
    out.append('end Wheel83');(outdir/(mod+'.lean')).write_text('\n'.join(out)+'\n')
# Dispatch the 105 verified small-prime cases, avoiding any tactic search on large terms.
out=['prelude']+['import '+m for m in allnames]+['namespace Wheel83','theorem no_half_cover (a : Nat → Nat) : ¬ Covered a := by']
for p in P[:3]:out.append(f'  have b{p} : a {p} % {p} < {p} := Nat.mod_lt _ (by decide)')
def go(ds,indent):
 if len(ds)==3:out.append(indent+'exact cert'+''.join(map(str,ds))+' a h3 h5 h7');return
 p=P[len(ds)]
 out.append(indent+f'have opts{p} : '+' ∨ '.join(f'a {p}%{p} = {i}' for i in range(p))+' := by omega')
 out.append(indent+'rcases '+f'opts{p} with '+' | '.join(f'h{p}' for i in range(p)))
 for i in range(p):
  offset=len(out);go(ds+[i],indent+'  ');out[offset]=indent+'· '+out[offset][len(indent)+2:]
go([],'  ')
out+=['end Wheel83','#print axioms Wheel83.no_half_cover']
(outdir/'Half83.lean').write_text('\n'.join(out)+'\n')
