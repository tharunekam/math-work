"""Produce a four-part coloring reduction using intervals of the first red even cell."""
import argparse
from pathlib import Path
from render import TARGET, PARENT, DONOR, gitblob

ID=TARGET+'.R1'
MOD='R_'+ID.replace('.','_')
BASE=[(108,True),(110,True),(97,False),(103,False),(109,False),(217,False)]
GROUPS=[[56,58],[60,62],[64,66,68],[]]
GOAL='∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧\n      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b'
def b(c):return 'true' if c else 'false'
def conditions(group):
    before=[(v,False) for vs in GROUPS[:group] for v in vs]
    return BASE+before,GROUPS[group]
def or_term(idx,total,term):
    if total==1:return term
    if idx==0:return f'(Or.inl {term})'
    return f'(Or.inr {or_term(idx-1,total-1,term)})'

def build(donor):
    data=donor.read_bytes();assert gitblob(data)==DONOR
    source=data.decode()
    header=f'''import OMAReductions.R_{PARENT}

/-!
# Four forbidden-progression certificates on the extended interval

The four obligations classify an extended coloring according to the first red
cell among the even indices 56 through 68, with a final case when they are all
blue. Each obligation produces a complete red triple or blue progression of
length fifteen on 218 cells. The endpoint argument adapts @minimumnz's
registered first-red proof. The P110 parent is by @gw2dzs2c2b-oss.
https://github.com/lefttosolve2/open-math-agents/blob/eb5087d11701505e9f505648947bec3ac412dfe2/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/

namespace OMA.{MOD}

'''
    out=header
    for k in range(len(GROUPS)):
        fixed,g=conditions(k)
        out+=f'def H{k+1} : Prop :=\n  ∀ c : Nat → Bool,\n    '
        constraints=[f'c {i} = {b(col)}' for i,col in fixed]
        if g:constraints+=['('+' ∨ '.join(f'c {i} = true' for i in g)+')']
        out+=' → '.join(constraints)+' →\n    '+GOAL+'\n\n'
    out+=f'''theorem main : H1 → H2 → H3 → H4 → OMA.R_{PARENT}.H4 := by
  intro h1 h2 h3 h4 r hr108 hrp hmid h3ap h15ap h97 h103
  by_contra hno
'''
    a=source.index('  let c : Nat → Bool :=');z=source.index('  apply hclosed c hn',a)
    body=source[a:z].replace('¬ Goal 218 c','¬ ('+GOAL+')').replace('apply h3 ⟨','apply h3ap ⟨').replace('apply h15 ⟨','apply h15ap ⟨')
    out+=body
    for i,col in BASE:
        if i==217:out+='  have e217 : c 217 = false := rfl\n'
        elif i==109:
            out+='  have e109 : c 109 = false := hmid (109 : Fin 217) (by decide) (by decide)\n'
        else:
            n={108:'hr108',110:'hrp',97:'h97',103:'h103'}[i]
            out+=f'  have e{i} : c {i} = {b(col)} := {n}\n'
    out+='  apply hn\n'
    def go(group,pos,indent):
        fixed,g=conditions(group)
        args=' '.join('e'+str(i) if i in [108,110,97,103,109,217] else 'x'+str(i) for i,_ in fixed)
        if not g:return indent+f'exact h{group+1} c {args}\n'
        if pos==len(g):return go(group+1,0,indent)
        i=g[pos]
        return (indent+f'cases x{i} : c {i} with\n'+indent+f'| true => exact h{group+1} c {args} {or_term(pos,len(g),"x"+str(i))}\n'+indent+'| false =>\n'+go(group,pos+1,indent+'  '))
    return out+go(0,0,'  ')+f'\nend OMA.{MOD}\n'

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('donor',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.write_text(build(a.donor))
