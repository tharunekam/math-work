from collections import defaultdict
from pathlib import Path
import hashlib,json,re,sys
p=Path(sys.argv[1]);p.mkdir(parents=True,exist_ok=True)
m=50849
fib=[0,1]
while len(fib)<91:fib.append(fib[-1]+fib[-2])
points=sorted({fib[s]+fib[t]**2 for s in range(2,91) for t in range(2,46)})
buckets=defaultdict(list)
for x in points:buckets[x%m].append(x)
slots=defaultdict(list)
for r,xs in sorted(buckets.items()):slots[r%257].append((r,xs))
ns='A154258.MaximumCommonPrime.Positive'
def write(name,body,imports=['Init']):
    lines=[f'import {x}' for x in imports]+['set_option maxHeartbeats 0','set_option maxRecDepth 200000',f'namespace {ns}','',body,'',f'end {ns}','']
    (p/(name+'.lean')).write_text('\n'.join(lines))
bucket_modules=[];word_modules=[]
for group in range(17):
    name=f'PositiveMaskBucket{group:02}';bucket_modules.append(name)
    lines=[f'def bucketPage{group:02} : Nat → List (Nat × List Nat)']
    for i in range(16):
        vals=slots.get(16*group+i)
        if vals: lines.append('  | '+str(i)+' => ['+','.join('('+str(r)+',['+','.join(map(str,xs))+'])' for r,xs in vals)+']')
    lines.append('  | _ => []');write(name,'\n'.join(lines))
invs=[pow(k,-1,m) for k in range(1,7)]
wheels=[]
for k,inv in enumerate(invs,1):
    mask=sum(1<<((r*inv)%m) for r in buckets);w=mask|(mask<<m)
    wheels.append(w); name=f'PositiveMaskWord{k}';word_modules.append(name)
    write(name,f'def word{k} : Nat := 0x{w:x}')
excepts={}
for r in buckets:
    a=(1<<m)-1
    for inv,w in zip(invs,wheels):a &= w >> ((r*inv)%m)
    assert a&1 and (a^1).bit_count()<=1
    if a!=1:excepts[r]=(a^1).bit_length()-1
assert len(excepts)==34
parts=['private def fibValues : Array Nat := #['+','.join(map(str,fib))+']',
       'def tableFib (i : Nat) : Nat := (fibValues[i]?).getD 0','',
       'private def slots (n : Nat) : List (Nat × List Nat) :=','  match n/16 with']
for g in range(17):parts.append(f'  | {g} => bucketPage{g:02} (n%16)')
parts+=['  | _ => []','','private def lookup (r : Nat) : List (Nat × List Nat) → List Nat','  | [] => []','  | (j,ys)::rest => if r=j then ys else lookup r rest','def bucket (r : Nat) : List Nat := lookup r (slots (r%257))','','def inverse : Nat → Nat']
parts.extend(f'  | {k} => {v}' for k,v in enumerate(invs,1));parts+=['  | _ => 0','','def wheel : Nat → Nat']
parts.extend(f'  | {k} => word{k}' for k in range(1,7));parts+=['  | _ => 0','',
'private def exceptionalPairs : List (Nat × Nat) := ['+','.join(f'({r},{v})' for r,v in sorted(excepts.items()))+']','',
'private def findExtra (r : Nat) : List (Nat × Nat) → Nat','  | [] => 0','  | (k,v)::more => if r=k then v else findExtra r more',
'def extra (r : Nat) : Nat := findExtra r exceptionalPairs','','def limitMask : Nat := 0x'+format((1<<m)-1,'x'),'']
tail=(Path(__file__).resolve().parent/'mask_predicates.lean.inc').read_text()
write('PositiveMaskData','\n'.join(parts)+tail, bucket_modules+word_modules)
