"""Specialize W23's kernel-checked lookup method to the primitive degree-26 certificate (four radix windows)."""
from array import array
from pathlib import Path
import argparse, csv, gzip, hashlib, re

parser=argparse.ArgumentParser()
parser.add_argument("template",type=Path)
parser.add_argument("certificate",type=Path) # verified packed TSV; 11 columns, no header
parser.add_argument("out",type=Path)
args=parser.parse_args()
out=args.out
out.mkdir(parents=True,exist_ok=True)
n=26
q=1<<n
order=q-1
modulus=67108935
red=modulus^q
width=128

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
checks=[(p,power(power(2,order//p)^1,order-1)) for p in (3,2731,8191)]
assert all(mult(power(2,order//p)^1,a)==1 for p,a in checks)
start=foundation.index('def packed20OrderChecks')
end=foundation.index('theorem packed20_canonical_model',start)
section=f"""def packed26OrderChecks : List (ℕ × ℕ) :=
  [{','.join(f'({p},{a})' for p,a in checks)}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem packed26_model_checks :
    packedPow 26 {red} 2 27 (2^26)=2 ∧ packedPow 26 {red} 2 26 {order}=1 ∧
      packed26OrderChecks.all (fun pt =>
        packedMul 26 {red} ((packedPow 26 {red} 2 26 ({order}/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed26_prime_check_index {{p : ℕ}} (hp : p.Prime) (hd : p∣{order}) :
    ∃ v : ℕ, (p,v)∈packed26OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : ({order} : ℕ)≠0)
  have ht : ({order} : ℕ).primeFactors={{3,2731,8191}} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
"""+''.join(f'  · exact ⟨{a},by decide⟩\n' for _,a in checks)+'\n'
tail=foundation[end:].replace('packed20','packed26')
tail=re.sub(r'\b20\b','26',tail)
tail=tail.replace(' 9',' '+str(red)).replace(':=9',':='+str(red))
foundation=(foundation[:start]+section+tail).replace('namespace MathFleet.W23.A401119','namespace MathFleet.W104.Degree26').replace('end MathFleet.W23.A401119','end MathFleet.W104.Degree26')
foundation=re.sub(r'/-!.*?-/', '/-! Degree-26 specialization of W23’s packed finite-field arithmetic. -/',foundation,count=1,flags=re.S)
put('Degree26Foundation.lean',foundation)

window=partA[:partA.index('def twentyLogGroup00')].rsplit('section',1)[0]
window=window.replace('import FleetResearch.W23.A401119.TwentyLogFoundation','import Degree26Foundation')
window=window.replace('MathFleet.W23.A401119','MathFleet.W104.Degree26')
window=re.sub(r'/-!.*?-/', '/-! Four radix windows for degree 26, adapted from W23 and W104 degree 22. -/',window,count=1,flags=re.S)
window=window.replace('twenty','degree26').replace('packed20','packed26')
numbers={20:n,9:red,1048576:q,1048575:order}
window=re.sub(r'(?<![\w])(?:'+ '|'.join(map(str,numbers))+r')(?![\w])',lambda m:str(numbers[int(m[0])]),window)
widths=[128,128,128,32]
exponents=[1,128,16384,2097152]
steps=[power(2,e) for e in exponents]
def table(step,width):
    v=1; t=0
    for i in range(width):
        t |= v<<(n*i)
        v=mult(v,step)
    return hex(t)
parts=[]
for i,(s,w,e) in enumerate(zip(steps,widths,exponents)):
    parts.append(f'def degree26Table{i} : ℕ := {table(s,w)}\n')
    parts.append(f"""set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem degree26_window{i}_check :
    packedWindowCheck 26 71 {w} degree26Table{i} {s} = true := by decide +kernel
""")
    if i:
        parts.append(f"""set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem degree26_jump{i}_check : packedPow 26 71 2 26 {e} = {s} := by decide +kernel
""")
parts.append("""def degree26WindowProduct (j : ℕ) : ℕ :=
  packedMul 26 71
    (packedMul 26 71
      (packedMul 26 71 (packedWindowEntry 26 degree26Table0 (j%128))
        (packedWindowEntry 26 degree26Table1 ((j/128)%128)))
      (packedWindowEntry 26 degree26Table2 ((j/128/128)%128)))
    (packedWindowEntry 26 degree26Table3 (j/128/128/128))

theorem degree26_window_product_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) (hz : z^26=packedValue z 26 71) {j : ℕ} (hj : j<67108864) :
    packedValue z 26 (degree26WindowProduct j) = (packedValue z 26 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
""")
for i in range(1,4):
    parts.append(f"""  have jump{i} : packedValue z 26 {steps[i]} = (packedValue z 26 2)^{exponents[i]} := by
    rw [← degree26_jump{i}_check]
    exact packed_pow_sound z h2 (by decide) 71 2 26 {exponents[i]} hz (by decide)
""")
parts.append("""  unfold degree26WindowProduct
  rw [packed_mul_sound z h2 26 71 _ _ hz,
      packed_mul_sound z h2 26 71 _ _ hz,
      packed_mul_sound z h2 26 71 _ _ hz,
      packed_window_entry_sound z (by decide) hz degree26_window0_check _ (Nat.mod_lt _ (by decide)),
      packed_window_entry_sound z (by decide) hz degree26_window1_check _ (Nat.mod_lt _ (by decide)),
      packed_window_entry_sound z (by decide) hz degree26_window2_check _ (Nat.mod_lt _ (by decide)),
      packed_window_entry_sound z (by decide) hz degree26_window3_check _ (by omega),
      jump1, jump2, jump3, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, ← pow_add]
  congr 1
  have hA := Nat.mod_add_div j 128
  have hB := Nat.mod_add_div (j/128) 128
  have hC := Nat.mod_add_div (j/128/128) 128
  omega

""")
i=window.index('def degree26LowerTable'); j=window.index('def degree26LogInput')
window=window[:i]+''.join(parts)+window[j:]
window+='\n#print axioms degree26_log_collision_six\nend MathFleet.W104.Degree26\n'
put('Degree26Window.lean',window)
# Input generation is untrusted: Lean checks every exact input reconstruction,
# output equality and six distinct points. Smoke is eight authenticated rows.
data=[list(map(int,line.split())) for line in args.certificate.read_text().splitlines() if line.strip()]
assert len(data) in (8,39573) and len({r[0] for r in data})==len(data)
assert all(len(r)==11 for r in data)
groups=[data[i:i+64] for i in range(0,len(data),64)]
chunks=39
for batch in range((len(groups)+chunks-1)//chunks):
    selected=groups[batch*chunks:(batch+1)*chunks]
    stem=f'Degree26Batch{batch:02d}'
    body=['import Degree26Window','namespace MathFleet.W104.Degree26','open OMA.S_oeis_a401119','set_option maxRecDepth 50000','set_option maxHeartbeats 30000000','']
    for j,group in enumerate(selected,batch*chunks):
        name=f'negative{j:03d}'
        terms=[]
        for r in group:
            ps=','.join(f'({r[i]},{r[i+1]},{r[i+2]})' for i in (2,5,8))
            terms.append(f'({r[0]},{r[1]},[{ps}])')
        body.extend([f'def {name} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=',
                     '  ['+',\n   '.join(terms)+']',
                     f'theorem {name}_checked : {name}.all degree26LogRowCheck=true := by decide +kernel',
                     f'theorem {name}_sound {{d b : ℕ}} {{ps : List (ℕ × ℕ × ℕ)}} (h : (d,b,ps) ∈ {name}) : 6 ≤ diffUnif 26 d := by',
                     f'  exact degree26_log_collision_six (List.all_eq_true.mp {name}_checked _ h)',
                     f'#print axioms {name}_sound',''])
    body.extend(['end MathFleet.W104.Degree26',''])
    put(stem+'.lean','\n'.join(body))
print(f'{len(data)} exact rows in {len(groups)} kernel-check groups, primitive={modulus}, steps={steps}')
