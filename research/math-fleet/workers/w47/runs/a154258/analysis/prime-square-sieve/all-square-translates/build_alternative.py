"""Certify an explicit out-of-window prime with Lean kernel trial division."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('output',type=Path);args=p.parse_args()
out=args.output;out.mkdir(exist_ok=True,parents=True)
prime=2999994959677
chunk_exp=12
group_exp=3
parts=53
capacity=2**(chunk_exp+group_exp)
assert prime<(2+parts*capacity)**2
names=[]
for g in range(parts):
    name=f'SunPrimeSegment{g:02d}'; names.append(name)
    lines=['module','prelude','public import PrimeTrial','public section', 'namespace SunA154258.AlternativePrime','open PrimeTrial','set_option maxRecDepth 16000','set_option maxHeartbeats 12000000','']
    for level in range(group_exp+1):
        for k in range(2**(group_exp-level)):
            begin=2+g*capacity+k*2**(chunk_exp+level)
            visibility='theorem' if level==group_exp else 'private theorem'
            decl=f'segment{g}_{level}_{k}'
            lines.append(f'{visibility} {decl} : block {prime} {begin} {chunk_exp+level} = true :=')
            if level==0:lines.append('  by decide +kernel')
            else:lines.append(f'  Bool.and_eq_true_iff.mpr ⟨segment{g}_{level-1}_{2*k}, segment{g}_{level-1}_{2*k+1}⟩')
    lines.extend([f'#print axioms segment{g}_{group_exp}_0','end SunA154258.AlternativePrime',''])
    (out/(name+'.lean')).write_text('\n'.join(lines))
lines=['module','prelude',*['public import '+n for n in names],'public import SquareWindowObstruction','public section','namespace SunA154258.AlternativePrime','open PrimeTrial','']
lines.extend([f'/-- The explicit prime lies strictly below the preceding-square interval. -/',f'theorem prime_factorization (a b : Nat) (h : a*b={prime}) : a=1 ∨ b=1 := by',
f'  apply irreducible_of_trial (limit := {2+parts*capacity}) (by decide) (by decide) _ a b h','  intro d lo hi'])
def branch(begin,end,indent):
    if end==begin+1:
        lines.append(f"{indent}exact sound {chunk_exp+group_exp} {2+begin*capacity} d segment{begin}_{group_exp}_0 (by omega) (by omega)")
    else:
        mid=(begin+end)//2
        lines.append(f"{indent}by_cases cut{mid} : d < {2+mid*capacity}")
        lines.append(indent+'·');branch(begin,mid,indent+'  ')
        lines.append(indent+'·');branch(mid,end,indent+'  ')
branch(0,parts,'  ')
lines.extend(['','#print axioms prime_factorization','end SunA154258.AlternativePrime',''])
(out/'SunAlternativePrime.lean').write_text('\n'.join(lines))
