"""Specialize W23's kernel-checked lookup method to the primitive degree-22 certificate."""
from array import array
from pathlib import Path
import argparse, csv, gzip, hashlib, re

parser=argparse.ArgumentParser()
parser.add_argument("template",type=Path)
parser.add_argument("certificate",type=Path)
parser.add_argument("out",type=Path)
args=parser.parse_args()
out=args.out
out.mkdir(parents=True,exist_ok=True)
n=22
q=1<<n
order=q-1
modulus=6974579
red=modulus^q
width=1<<11

def sha(data): return hashlib.sha256(data).hexdigest()
def put(name,text): (out/name).write_text(text)
def mult(a,b):
    ans=0
    while b:
        if b&1: ans^=a
        a<<=1
        if a&q: a^=modulus
        b>>=1
    return ans
def power(a,e):
    ans=1
    while e:
        if e&1: ans=mult(ans,a)
        a=mult(a,a)
        e>>=1
    return ans

foundation=(args.template/'TwentyLogFoundation.lean').read_text()
assert sha(foundation.encode())=='8c2d99b0a925789d8c063a01f8610cf9a7ada03fde09039a71f5ae1d0ee2c4d7'
partA=(args.template/'TwentyLogChecksA.lean').read_text()
assert sha(partA.encode())=='dda18ce98059d30ca393ec18fa989c834372a18add333f2b7703db3c6c307731'
checks=[(p,power(power(2,order//p)^1,order-1)) for p in (3,23,89,683)]
assert all(mult(power(2,order//p)^1,a)==1 for p,a in checks)
start=foundation.index('def packed20OrderChecks')
end=foundation.index('theorem packed20_canonical_model',start)
section=f"""def packed22OrderChecks : List (ℕ × ℕ) :=
  [{','.join(f'({p},{a})' for p,a in checks)}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem packed22_model_checks :
    packedPow 22 {red} 2 23 (2^22)=2 ∧ packedPow 22 {red} 2 22 {order}=1 ∧
      packed22OrderChecks.all (fun pt =>
        packedMul 22 {red} ((packedPow 22 {red} 2 22 ({order}/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed22_prime_check_index {{p : ℕ}} (hp : p.Prime) (hd : p∣{order}) :
    ∃ v : ℕ, (p,v)∈packed22OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : ({order} : ℕ)≠0)
  have ht : ({order} : ℕ).primeFactors={{3,23,89,683}} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl
"""+''.join(f'  · exact ⟨{a},by decide⟩\n' for _,a in checks)+'\n'
tail=foundation[end:].replace('packed20','packed22')
tail=re.sub(r'\b20\b','22',tail)
tail=tail.replace(' 9',' '+str(red)).replace(':=9',':='+str(red))
foundation=(foundation[:start]+section+tail).replace('namespace MathFleet.W23.A401119','namespace MathFleet.W104.Degree22').replace('end MathFleet.W23.A401119','end MathFleet.W104.Degree22')
foundation=re.sub(r'/-!.*?-/', '/-! Degree-22 specialization of W23’s packed finite-field arithmetic. -/',foundation,count=1,flags=re.S)
put('Degree22Foundation.lean',foundation)
window=partA[:partA.index('def twentyLogGroup00')].rsplit('section',1)[0]
window=window.replace('import FleetResearch.W23.A401119.TwentyLogFoundation','import Degree22Foundation')
window=window.replace('MathFleet.W23.A401119','MathFleet.W104.Degree22')
window=re.sub(r'/-!.*?-/', '/-! Two verified 2048-entry windows for the primitive field generator. -/',window,count=1,flags=re.S)
window=window.replace('twenty','degree22').replace('packed20','packed22')
jump=power(2,width)
def packed_table(step):
    v=1
    table=0
    for j in range(width):
        table |= v<<(n*j)
        v=mult(v,step)
    return hex(table)
window=re.sub(r'(def degree22LowerTable : ℕ := )0x[0-9a-f]+',lambda m:m[1]+packed_table(2),window)
window=re.sub(r'(def degree22UpperTable : ℕ := )0x[0-9a-f]+',lambda m:m[1]+packed_table(jump),window)
numbers={20:n,9:red,1024:width,1048576:q,1048575:order,286979:jump,11:12}
window=re.sub(r'(?<![\w])(?:'+ '|'.join(map(str,numbers))+r')(?![\w])',lambda m:str(numbers[int(m[0])]),window)
window+='\n#print axioms degree22_log_collision_six\nend MathFleet.W104.Degree22\n'
put('Degree22Window.lean',window)
# Produce all six logarithms for every row. The Lean proof checks every lookup back to
# its actual input and checks the computed differential output, independent of this generator.
logs=array('I',[order])*q
x=1
for i in range(order):
    assert logs[x]==order
    logs[x]=i
    x<<=1
    if x&q: x^=modulus
assert x==1
blob=args.certificate.read_bytes()
assert sha(blob)=='c9c0507f643ed116b48d638751114d86cd3da2706e2cb7cf77780ecd2ac83cae'
data=list(csv.DictReader(gzip.decompress(blob).decode().splitlines()))
assert len(data)==10561 and len({int(r['d']) for r in data})==10561
groups=[data[i:i+64] for i in range(0,len(data),64)]
chunks=(len(groups)+7)//8
names=[]
for batch in range(8):
    selected=groups[batch*chunks:(batch+1)*chunks]
    stem=f'Degree22Batch{batch:02d}'
    body=['import Degree22Window','namespace MathFleet.W104.Degree22','set_option maxRecDepth 50000','set_option maxHeartbeats 20000000','']
    for j,group in enumerate(selected,batch*chunks):
        name=f'negative{j:03d}'
        terms=[]
        for r in group:
            pts=[int(r['x'+str(i)]) for i in range(3)]
            ps=','.join(f'({v},{logs[v]},{logs[v^1]})' for v in pts)
            terms.append(f"({r['d']},{r['b']},[{ps}])")
        body.extend([f'def {name} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=',
                     '  ['+',\n   '.join(terms)+']',
                     f'theorem {name}_checked : {name}.all degree22LogRowCheck=true := by decide +kernel',''])
        names.append(name)
    body.extend(['end MathFleet.W104.Degree22',''])
    put(stem+'.lean','\n'.join(body))
print(f'{len(data)} exact reciprocal representatives, {len(groups)} kernel-check groups generated in 8 modules, primitive={modulus}, step={jump}')
