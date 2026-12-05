"""Construct a verified generator and three compact exponent windows for GF(2^30)."""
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
n=30
Q=1<<30
M=Q-1
modulus=0x40000053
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
    return hex(sum(v<<(30*i) for i,v in enumerate(values)))
factors=[3,7,11,31,151,331]
checks=[(p,power(power(2,M//p)^1,M-1)) for p in factors]
assert all(mult(power(2,M//p)^1,v)==1 for p,v in checks)
head="""import Degree22Foundation
namespace MathFleet.W104.Degree30
open MathFleet.W104.Degree22 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
"""
model=head+"def packed30OrderChecks : List (ℕ × ℕ) := ["+",".join(f"({p},{v})" for p,v in checks)+"]\n"
model+="""
theorem packed30_model_checks :
    packedPow 30 83 2 31 (2^30)=2 ∧ packedPow 30 83 2 30 1073741823=1 ∧
      packed30OrderChecks.all (fun pt =>
        packedMul 30 83 ((packedPow 30 83 2 30 (1073741823/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel
theorem packed30_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣1073741823) :
    ∃ v : ℕ, (p,v)∈packed30OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (1073741823 : ℕ)≠0)
  have ht : (1073741823 : ℕ).primeFactors={3,7,11,31,151,331} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
"""
model+="".join(f"  · exact ⟨{v},by decide⟩\n" for p,v in checks)
def specialize(s):
    s=s.replace("MathFleet.W104.Degree22","MathFleet.W104.Degree30").replace("degree22","degree30").replace("packed22","packed30")
    return re.sub(r"\b(22|2780275|4194303|4194304)\b",lambda m:{"22":"30","2780275":"83","4194303":"1073741823","4194304":"1073741824"}[m[1]],s)
model+=specialize(orig_foundation.split("theorem packed22_canonical_model",1)[1].split("\nend\n",1)[0]).join(["theorem packed30_canonical_model",""])
model+="\n#print axioms packed30_canonical_model\nend MathFleet.W104.Degree30\n"
(out/"Degree30Foundation.lean").write_text(model)
window=head.replace("import Degree22Foundation","import Degree30Foundation")+"\nsection\n"
steps=[power(2,1),power(2,1024),power(2,1048576)]
for i,(step,width) in enumerate(zip(steps,[1024,1024,1024])):
    vals=[1]
    for j in range(1,width): vals.append(mult(vals[-1],step))
    window+=f"def table{i} : ℕ := {pack(vals)}\n"
    window+=f"theorem table{i}_checked : packedWindowCheck 30 83 {width} table{i} {step}=true := by decide +kernel\n"
window+=f"""
theorem jump1_checked : packedPow 30 83 2 11 1024 = {steps[1]} := by decide +kernel
theorem jump2_checked : packedPow 30 83 2 21 1048576 = {steps[2]} := by decide +kernel

def degree30WindowProduct (j : ℕ) : ℕ :=
  packedMul 30 83 (packedWindowEntry 30 table0 (j%1024))
    (packedMul 30 83 (packedWindowEntry 30 table1 ((j/1024)%1024))
      (packedWindowEntry 30 table2 (j/1048576)))

theorem degree30_window_product_sound {{K : Type*}} [Field K] [CharP K 2]
    (z : K) (hz : z^30=packedValue z 30 83) {{j : ℕ}} (hj : j<1073741824) :
    packedValue z 30 (degree30WindowProduct j) = (packedValue z 30 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have h1 : packedValue z 30 {steps[1]} = (packedValue z 30 2)^1024 := by
    rw [← jump1_checked]
    exact packed_pow_sound z h2 (by decide) 83 2 11 1024 hz (by decide)
  have hmid : packedValue z 30 {steps[2]} = (packedValue z 30 2)^1048576 := by
    rw [← jump2_checked]
    exact packed_pow_sound z h2 (by decide) 83 2 21 1048576 hz (by decide)
  have hdiv : (j/1024)/1024=j/1048576 := Nat.div_div_eq_div_mul j 1024 1024
  have hj1 := Nat.mod_add_div j 1024
  have hj2 := Nat.mod_add_div (j/1024) 1024
  rw [hdiv] at hj2
  unfold degree30WindowProduct
  rw [packed_mul_sound z h2 30 83 _ _ hz, packed_mul_sound z h2 30 83 _ _ hz,
    packed_window_entry_sound z (by decide) hz table0_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table1_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table2_checked _ (by omega),
    h1, hmid, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

"""
window+=specialize(original[original.index("def degree22LogInput"):])
(out/"Degree30Window.lean").write_text(window)
print("Verified input ZIP and generated physical model and three windows",steps,checks,flush=True)
