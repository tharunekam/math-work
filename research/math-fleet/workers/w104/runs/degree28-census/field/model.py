"""Construct a verified generator and three compact exponent windows for GF(2^28)."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import re
import sys

archive,out=map(Path,sys.argv[1:])
assert sha256(archive.read_bytes()).hexdigest()=="378d247d68b927986c9b3c222a854dc889f6422ced24282d8535f9d2d52f0153"
out.mkdir(exist_ok=True,parents=True)
with ZipFile(archive) as z:
    original=z.read("degree22-complete/Degree22Window.lean").decode()
    orig_foundation=z.read("degree22-complete/Degree22Foundation.lean").decode()
n=28
Q=1<<28
M=Q-1
modulus=0x10000009
red=modulus^Q
def mult(v,w):
    res=0
    while w:
        if w&1: res^=v
        w>>=1;v<<=1
        if v&Q: v^=modulus
    return res
def power(v,d):
    res=1
    while d:
        if d&1: res=mult(res,v)
        v=mult(v,v);d>>=1
    return res
def pack(values):
    return hex(sum(v<<(28*i) for i,v in enumerate(values)))
factors=[3,5,29,43,113,127]
checks=[(p,power(power(2,M//p)^1,M-1)) for p in factors]
assert all(mult(power(2,M//p)^1,v)==1 for p,v in checks)
head="""import Degree22Foundation
namespace MathFleet.W104.Degree28
open MathFleet.W104.Degree22 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
"""
model=head+"def packed28OrderChecks : List (ℕ × ℕ) := ["+",".join(f"({p},{v})" for p,v in checks)+"]\n"
model+="""
theorem packed28_model_checks :
    packedPow 28 9 2 29 (2^28)=2 ∧ packedPow 28 9 2 28 268435455=1 ∧
      packed28OrderChecks.all (fun pt =>
        packedMul 28 9 ((packedPow 28 9 2 28 (268435455/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel
theorem packed28_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣268435455) :
    ∃ v : ℕ, (p,v)∈packed28OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (268435455 : ℕ)≠0)
  have ht : (268435455 : ℕ).primeFactors={3,5,29,43,113,127} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
"""
model+="".join(f"  · exact ⟨{v},by decide⟩\n" for p,v in checks)
def specialize(s):
    s=s.replace("MathFleet.W104.Degree22","MathFleet.W104.Degree28").replace("degree22","degree28").replace("packed22","packed28")
    return re.sub(r"\b(22|2780275|4194303|4194304)\b",lambda m:{"22":"28","2780275":"9","4194303":"268435455","4194304":"268435456"}[m[1]],s)
model+=specialize(orig_foundation.split("theorem packed22_canonical_model",1)[1].split("\nend\n",1)[0]).join(["theorem packed28_canonical_model",""])
model+="\n#print axioms packed28_canonical_model\nend MathFleet.W104.Degree28\n"
(out/"Degree28Foundation.lean").write_text(model)
window=head.replace("import Degree22Foundation","import Degree28Foundation")+"\nsection\n"
steps=[power(2,1),power(2,512),power(2,262144)]
for i,(step,width) in enumerate(zip(steps,[512,512,1024])):
    vals=[1]
    for j in range(1,width): vals.append(mult(vals[-1],step))
    window+=f"def table{i} : ℕ := {pack(vals)}\n"
    window+=f"theorem table{i}_checked : packedWindowCheck 28 9 {width} table{i} {step}=true := by decide +kernel\n"
window+=f"""
theorem jump1_checked : packedPow 28 9 2 10 512 = {steps[1]} := by decide +kernel
theorem jump2_checked : packedPow 28 9 2 19 262144 = {steps[2]} := by decide +kernel

def degree28WindowProduct (j : ℕ) : ℕ :=
  packedMul 28 9 (packedWindowEntry 28 table0 (j%512))
    (packedMul 28 9 (packedWindowEntry 28 table1 ((j/512)%512))
      (packedWindowEntry 28 table2 (j/262144)))

theorem degree28_window_product_sound {{K : Type*}} [Field K] [CharP K 2]
    (z : K) (hz : z^28=packedValue z 28 9) {{j : ℕ}} (hj : j<268435456) :
    packedValue z 28 (degree28WindowProduct j) = (packedValue z 28 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have h1 : packedValue z 28 {steps[1]} = (packedValue z 28 2)^512 := by
    rw [← jump1_checked]
    exact packed_pow_sound z h2 (by decide) 9 2 10 512 hz (by decide)
  have hmid : packedValue z 28 {steps[2]} = (packedValue z 28 2)^262144 := by
    rw [← jump2_checked]
    exact packed_pow_sound z h2 (by decide) 9 2 19 262144 hz (by decide)
  have hdiv : (j/512)/512=j/262144 := Nat.div_div_eq_div_mul j 512 512
  have hj1 := Nat.mod_add_div j 512
  have hj2 := Nat.mod_add_div (j/512) 512
  rw [hdiv] at hj2
  unfold degree28WindowProduct
  rw [packed_mul_sound z h2 28 9 _ _ hz, packed_mul_sound z h2 28 9 _ _ hz,
    packed_window_entry_sound z (by decide) hz table0_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table1_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table2_checked _ (by omega),
    h1, hmid, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

"""
window+=specialize(original[original.index("def degree22LogInput"):])
(out/"Degree28Window.lean").write_text(window)
print("Verified input ZIP and generated physical model and three windows",steps,checks,flush=True)
