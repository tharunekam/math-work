"""Construct a verified generator and three compact exponent windows for GF(2^26)."""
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
n=26
Q=1<<26
M=Q-1
modulus=0x4000047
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
    return hex(sum(v<<(26*i) for i,v in enumerate(values)))
factors=[3,2731,8191]
checks=[(p,power(power(2,M//p)^1,M-1)) for p in factors]
assert all(mult(power(2,M//p)^1,v)==1 for p,v in checks)
head="""import Degree22Foundation
namespace MathFleet.W104.Degree26
open MathFleet.W104.Degree22 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
"""
model=head+"def packed26OrderChecks : List (ℕ × ℕ) := ["+",".join(f"({p},{v})" for p,v in checks)+"]\n"
model+="""
theorem packed26_model_checks :
    packedPow 26 71 2 27 (2^26)=2 ∧ packedPow 26 71 2 26 67108863=1 ∧
      packed26OrderChecks.all (fun pt =>
        packedMul 26 71 ((packedPow 26 71 2 26 (67108863/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel
theorem packed26_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣67108863) :
    ∃ v : ℕ, (p,v)∈packed26OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (67108863 : ℕ)≠0)
  have ht : (67108863 : ℕ).primeFactors={3,2731,8191} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
"""
model+="".join(f"  · exact ⟨{v},by decide⟩\n" for p,v in checks)
def specialize(s):
    s=s.replace("MathFleet.W104.Degree22","MathFleet.W104.Degree26").replace("degree22","degree26").replace("packed22","packed26")
    return re.sub(r"\b(22|2780275|4194303|4194304)\b",lambda m:{"22":"26","2780275":"71","4194303":"67108863","4194304":"67108864"}[m[1]],s)
model+=specialize(orig_foundation.split("theorem packed22_canonical_model",1)[1].split("\nend\n",1)[0]).join(["theorem packed26_canonical_model",""])
model+="\n#print axioms packed26_canonical_model\nend MathFleet.W104.Degree26\n"
(out/"Degree26Foundation.lean").write_text(model)
window=head.replace("import Degree22Foundation","import Degree26Foundation")+"\nsection\n"
steps=[power(2,1),power(2,512),power(2,262144)]
for i,(step,width) in enumerate(zip(steps,[512,512,256])):
    vals=[1]
    for j in range(1,width): vals.append(mult(vals[-1],step))
    window+=f"def table{i} : ℕ := {pack(vals)}\n"
    window+=f"theorem table{i}_checked : packedWindowCheck 26 71 {width} table{i} {step}=true := by decide +kernel\n"
window+=f"""
theorem jump1_checked : packedPow 26 71 2 10 512 = {steps[1]} := by decide +kernel
theorem jump2_checked : packedPow 26 71 2 19 262144 = {steps[2]} := by decide +kernel

def degree26WindowProduct (j : ℕ) : ℕ :=
  packedMul 26 71 (packedWindowEntry 26 table0 (j%512))
    (packedMul 26 71 (packedWindowEntry 26 table1 ((j/512)%512))
      (packedWindowEntry 26 table2 (j/262144)))

theorem degree26_window_product_sound {{K : Type*}} [Field K] [CharP K 2]
    (z : K) (hz : z^26=packedValue z 26 71) {{j : ℕ}} (hj : j<67108864) :
    packedValue z 26 (degree26WindowProduct j) = (packedValue z 26 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have h1 : packedValue z 26 {steps[1]} = (packedValue z 26 2)^512 := by
    rw [← jump1_checked]
    exact packed_pow_sound z h2 (by decide) 71 2 10 512 hz (by decide)
  have hmid : packedValue z 26 {steps[2]} = (packedValue z 26 2)^262144 := by
    rw [← jump2_checked]
    exact packed_pow_sound z h2 (by decide) 71 2 19 262144 hz (by decide)
  have hdiv : (j/512)/512=j/262144 := Nat.div_div_eq_div_mul j 512 512
  have hj1 := Nat.mod_add_div j 512
  have hj2 := Nat.mod_add_div (j/512) 512
  rw [hdiv] at hj2
  unfold degree26WindowProduct
  rw [packed_mul_sound z h2 26 71 _ _ hz, packed_mul_sound z h2 26 71 _ _ hz,
    packed_window_entry_sound z (by decide) hz table0_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table1_checked _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz table2_checked _ (by omega),
    h1, hmid, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

"""
window+=specialize(original[original.index("def degree22LogInput"):])
(out/"Degree26Window.lean").write_text(window)
print("Verified input ZIP and generated physical model and three windows",steps,checks,flush=True)
