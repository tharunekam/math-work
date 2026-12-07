"""Generate ordinary-divisor Lean primality proofs for every first-shell prime and both extrema."""
import argparse, json, math
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("menus",type=Path);ap.add_argument("output",type=Path)
args=ap.parse_args();out=args.output;m=1732051
ds=next(x[1:] for x in (list(map(int,line.split())) for line in args.menus.open()) if x[0]==m)
menu=[m*m-d for d in ds];extra=[2999994959677,3080585955049,3462410124469]
P=math.prod(sorted(set(menu+extra)));k=13;span=2**k
groups=math.isqrt(max(menu+extra))//span+1;limit=2+groups*span
head='module\nprelude\npublic import BatchTrial\n@[expose] public section\nnamespace SunA154258.MenuTrial\nopen BatchTrial\nset_option maxRecDepth 32000\nset_option maxHeartbeats 64000000\n'
def write(name,s):
    (out/(name+'.lean')).write_text(s+'\nend SunA154258.MenuTrial\n')
write('SunBatchProduct',head+f'def P : Nat := 0x{P:x}\n')
order=['SunBatchProduct'];blocks=[]
for g in range(groups):
    start=2+g*span;v=1
    for d in range(start,start+span):v=v*d%P
    inv=pow(v,-1,P);name=f'SunBatchBlock{g:03d}';blocks.append(name);order.append(name)
    s=head.replace('public import BatchTrial','public import SunBatchProduct')+f'''
private theorem unit_{g} : (interval {start} {k} * 0x{inv:x}) % P = 1 := by decide +kernel
theorem exclude_{g} (d : Nat) (low : {start}≤d) (high : d<{start+span}) (h : d∣P) : d=1 :=
  excludes P {start} {k} _ unit_{g} d low high h
'''
    write(name,s)
def tree(lo,hi,pad):
    if hi==lo+1:return [pad+f'exact exclude_{lo} d (by omega) (by omega) dvd']
    mid=(lo+hi)//2
    return [pad+f'by_cases cut{mid} : d<{2+mid*span}',pad+'·']+tree(lo,mid,pad+'  ')+[pad+'·']+tree(mid,hi,pad+'  ')
group_names=[]
# Keeping the import graph and Omega contexts small avoids unnecessary memory use.
for i in range(0,groups,12):
    end=min(i+12,groups);name=f'SunBatchAssembly{i//12:02d}';group_names.append(name);order.append(name)
    s=head.replace('public import BatchTrial','\n'.join('public import '+n for n in blocks[i:end]))
    s+=f'\ntheorem from_{i} (d : Nat) (lo : {2+i*span}≤d) (hi : d<{2+end*span}) (dvd : d∣P) : d=1 := by\n'+'\n'.join(tree(i,end,'  '))+'\n'
    write(name,s)
s=head.replace('public import BatchTrial','\n'.join('public import '+n for n in group_names)+'\npublic import SunMenu1732051Coverage')
s+=f'\nprivate theorem clean (d : Nat) (lo : 2≤d) (hi : d<{limit}) (dvd : d∣P) : d=1 := by\n'
def assemble(l,h,pad):
    if h==l+1:return [pad+f'exact from_{12*l} d (by omega) (by omega) dvd']
    mid=(l+h)//2
    return [pad+f'by_cases at_{mid} : d<{2+12*mid*span}',pad+'·']+assemble(l,mid,pad+'  ')+[pad+'·']+assemble(mid,h,pad+'  ')
s+='\n'.join(assemble(0,len(group_names),'  '))+'\n'
for p in sorted(set(menu+extra)):
    s+=f'\ntheorem prime_{p} : PrimeSquareGap.Prime {p} :=\n  prime_of_product (P:=P) (limit:={limit}) (by decide +kernel) (by decide) (by decide) clean\n'
s+='\nopen FiniteMenu\nopen SunA154258.Shell1732051\n'
chain='⟨'+', '.join([f'prime_{p}' for p in menu]+['True.intro'])+'⟩'
s+=f'''
theorem prime_all_shifts (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2)=f k+f (k+1)) (i j : Nat) (hi : 1<i) (hj : 1<j)
    (eligible : f i%2=1 ∨ f j%2=1) (bound : f i+(f j)^2≤2*{m}) :
    Below f PrimeSquareGap.Prime {m} (f i+(f j)^2) := by
  have known : Every PrimeSquareGap.Prime primes := {chain}
  exact all_shifts f z o rec PrimeSquareGap.Prime (fun _ h => of_mem known h) i j hi hj eligible bound

#print axioms prime_all_shifts
'''
write('SunBatchComplete',s);order.append('SunBatchComplete')
(out/'sun-batch-plan.json').write_text(json.dumps(dict(P_bits=P.bit_length(),count=len(set(menu+extra)),groups=groups,exponent=k,limit=limit,order=order),indent=2)+'\n')
print(groups,limit,len(order),P.bit_length())
