"""Emit the exact finite-factor proof that no larger prime summand is possible."""
from pathlib import Path
import argparse, json
a=argparse.ArgumentParser();a.add_argument('extremal_json',type=Path);a.add_argument('destination',type=Path);a.add_argument('--root',type=int);opts=a.parse_args()
raw=json.loads(opts.extremal_json.read_text())
cases=raw.get('forced_examples',[])
case=next(x for x in cases if x['m']==opts.root) if opts.root else (raw.get('largest_absolute_retreat') or max(cases,key=lambda x:x['retreat']))
n=case['n'];floor=case['prime'];f=[0,1]
while f[-1]<=n-floor:f.append(sum(f[-2:]))
rows=len(f)-1;columns=next(i for i,y in enumerate(f) if y*y>n-floor)
factors=dict(case.get('larger_odd_residuals_factored') or case['factored_larger_odd_residuals'])
table=[];seen=set()
for i in range(rows):
    block=[]
    for j in range(columns):
        candidate=n-f[i]-f[j]*f[j]
        good=i>=2 and j>=2 and (f[i]%2 or f[j]%2) and candidate>floor and candidate%2==1
        d=factors[candidate] if good else 0
        if good:
            assert 1<d<candidate and candidate%d==0
            seen.add(candidate)
        block.append(d)
    table.append(', '.join(map(str,block)))
assert seen==set(factors)
def split(lo,hi,indent):
    if hi==lo+1:
        return [f'{indent}have ix : i.val = {lo} := by omega',f'{indent}rw [ix]',f'{indent}exact row{lo} j']
    mid=(lo+hi)//2
    return [f'{indent}by_cases cut{mid} : i.val < {mid}',indent+'·']+split(lo,mid,indent+'  ')+[indent+'·']+split(mid,hi,indent+'  ')
row_proofs='\n'.join(f'private theorem row{i} : ∀ j : Fin {columns}, check {n} {floor} {columns} factors {i} j.val = true := by decide +kernel' for i in range(rows))
splits='\n'.join(split(0,rows,'  '))
out=f'''module
prelude
public import FiniteSunUpper
public section
namespace SunA154258.FiniteUpper.Case{case['m']}
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def factors : Array Nat := #[
    '''+',\n    '.join(table)+f''']

{row_proofs}

private theorem verified : ∀ i : Fin {rows}, ∀ j : Fin {columns},
    check {n} {floor} {columns} factors i.val j.val = true := by
  intro i j
  have top := i.isLt
{splits}

/-- Every eligible odd prime summand for this input is at least {case['retreat']:,} below the square center. -/
theorem sharp_upper (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (p i j : Nat) (hi : 1<i) (hj : 1<j)
    (hp : p%2=1) (eligible : f i%2=1 ∨ f j%2=1) (eq : p + f i + (f j)^2 = {n})
    (prime : ∀ d, 1<d → d<p → p%d≠0) : p+{case['retreat']} ≤ {case['m']}^2 := by
  have ub := bound_of_table f z o rec {n} {floor} {rows} {columns} factors
    (by decide +kernel) (by decide +kernel) verified p i j hi hj hp eligible eq prime
  omega

#print axioms sharp_upper
end SunA154258.FiniteUpper.Case{case['m']}
'''
opts.destination.write_text(out)
print(rows,columns,len(seen))
