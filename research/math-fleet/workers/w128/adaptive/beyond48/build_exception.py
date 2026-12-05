"""Emit pure kernel proofs that each exceptional prefix pattern costs at least two points."""
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
def values(rows,den,selected):
    counts=[0]*90;cost=0
    for a,d,w,k,p in rows:
        cost+=p*k
        for i in range(a,a+w*d,d):counts[i]+=p
    return cost+sum(max(0,den-c) for c in counts)-sum(max(0,counts[i]-den) for i in selected)
def make():
    source=['import ShardedCover','','namespace FourTermInterval.AffineCover.Exception45',
            'set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
    data=json.loads((HERE/'exception-cost.json').read_text());out=[]
    for j,cert in enumerate(data):
        D=cert['denominator'];rows=cert['rows']+[[0,1,24,14,D],[24,1,18,11,D]]
        selected=cert['selected_prefix'].copy()
        for i in selected.copy():
            shorter=[k for k in selected if k!=i]
            if values(rows,D,shorter)<47*D:selected=shorter
        rhs=values(rows,D,selected);assert rhs<47*D
        ys='['+','.join(map(str,selected))+']'
        items=', '.join('⟨'+','.join(map(str,r))+'⟩' for r in rows)
        source.extend([f'def prefix{j} : List Nat := {ys}',f'private def dual{j} : Certificate := .dual {D} [{items}]',
             f'theorem ifPrefix{j} {{s : Nat → Bool}} (free : Free s 90)',
             f'    (chosen : ∀ i ∈ prefix{j}, s i = true) : count s 0 90 ≤ 46 := by',
             f'  have result : ConditionalBranch verifiedBank 90 46 prefix{j} [] :=',
             f'    branch_leaf dual{j} (by decide +kernel)',
             f'  exact result verifiedBank_sound s free chosen (by simp)',
             f'#print axioms ifPrefix{j}',''])
        out.append({'prefix':selected,'denominator':D,'adjusted_cost':rhs,'bound':46,'rows':rows})
    source.append('end FourTermInterval.AffineCover.Exception45')
    (HERE/'Exception45.lean').write_text('\n'.join(source)+'\n')
    (HERE/'exception46.json').write_text(json.dumps(out,indent=2)+'\n')
    for x in out:print(x['prefix'],x['adjusted_cost'],47*x['denominator'])
if __name__=='__main__':make()
