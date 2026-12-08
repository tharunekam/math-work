prelude
import Init.Data.List.Range
import Init.Data.Array.Lemmas
import Init.Data.Nat.Bitwise
import Init.Omega
import lemmas.SunPowerOrbits

/-! Checking a list of modular obstructions and explicit binary-norm witnesses
for a single residue class of inputs in Sun's four-square problem. -/
namespace SunOptimalWindow

def modulus : Nat := 3129357
def inputResidue : Nat := 1783397
def limit : Nat := 14818

/-- Exponents of 9 and 25 visit only the two listed residue sets. -/
structure Rule where
  m : Nat
  z : Nat
  nine : List Nat
  twentyFive : List Nat
deriving Inhabited

def valid (A B : Nat) (w : Rule) : Bool :=
  decide (w.m ∣ modulus) && SunPowerOrbits.orbit w.m 9 w.nine && SunPowerOrbits.orbit w.m 25 w.twentyFive &&
  w.nine.all fun x => w.twentyFive.all fun y =>
    decide ((A*x+B*y+w.z)%w.m ≠ inputResidue%w.m)

private theorem rejects {A B n b d t : Nat} {w : Rule}
    (hn : n%modulus=inputResidue) (split : n=A*9^b+B*25^d+t)
    (ok : valid A B w=true) (bad : t%w.m=w.z) : False := by
  obtain ⟨rest, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest, orb25⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨level, orb9⟩ := Bool.and_eq_true_iff.mp rest
  have lev := of_decide_eq_true level
  have nm : n%w.m = inputResidue%w.m := by
    rw [← Nat.mod_mod_of_dvd n lev, hn]
  exact SunPowerOrbits.rejects (K:=1) (by simpa using split) nm bad orb9 orb25
    (by simpa only [Nat.one_mul] using all)

/-- Codes below 128 name an obstruction row. Other codes carry the two roots. -/
def checkCode (rules : Array Rule) (t code : Nat) : Bool :=
  if code < 128 then
    let w := rules[code]?.getD default
    decide (code < rules.size ∧ t%w.m=w.z)
  else
    let v := code - 128
    decide (t=(v%128)^2+(v/128)^2)

theorem complete {A B n b d t code : Nat} (rules : Array Rule)
    (hr : ∀ i : Fin rules.size, valid A B rules[i] = true)
    (hn : n%modulus=inputResidue) (split : n=A*9^b+B*25^d+t)
    (h : checkCode rules t code = true) : ∃ x y : Nat, t=x^2+y^2 := by
  unfold checkCode at h
  split at h
  · obtain ⟨hi, hz⟩ := of_decide_eq_true h
    have eqr : rules[code]?.getD default = rules[code] := by simp [hi]
    rw [eqr] at hz
    exact False.elim (rejects hn split (hr ⟨code,hi⟩) hz)
  · exact ⟨(code-128)%128,(code-128)/128,of_decide_eq_true h⟩

def codeAt (word : Nat → Nat) (i : Nat) : Nat :=
  ((word (i/16)) >>> (15*(i%16))) % 32768

def blockOK (rules : Array Rule) (word : Nat → Nat) (a z : Nat) : Bool :=
  (List.range 16).all fun j =>
    let i := 16*a+j
    let t := 8*i+z
    decide (limit≤t) || checkCode rules t (codeAt word i)

theorem extract {t z : Nat} (rules : Array Rule) (word : Nat → Nat)
    (h : t%8=z) (ht : t<limit)
    (checked : ∀ a, a<116 → blockOK rules word a z=true) :
    checkCode rules t (codeAt word (t/8)) = true := by
  let i := t/8
  have ha : i/16<116 := by dsimp [i]; unfold limit at ht; omega
  have hj := Nat.mod_lt i (by decide : 0<16)
  have test := List.all_eq_true.mp (checked (i/16) ha) (i%16) (List.mem_range.mpr hj)
  change (decide (limit ≤ 8*(16*(i/16)+i%16)+z) ||
    checkCode rules (8*(16*(i/16)+i%16)+z) (codeAt word (16*(i/16)+i%16)))=true at test
  have index : 16*(i/16)+i%16=i := by omega
  have value : 8*i+z=t := by dsimp [i]; omega
  rw [index,value] at test
  simpa only [Nat.not_le.mpr ht, decide_false, Bool.false_or] using test

theorem gapMod {A B n b d t : Nat} (hn : n%8=7) (split : n=A*9^b+B*25^d+t) :
    (A+B+t)%8=7 := by
  have p9 : 9^b%8=1 := by rw [Nat.pow_mod, show 9%8=1 by decide,Nat.one_pow]
  have p25 : 25^d%8=1 := by rw [Nat.pow_mod, show 25%8=1 by decide,Nat.one_pow]
  rw [split] at hn
  simpa only [Nat.add_mod, Nat.mul_mod, p9, p25, Nat.mul_one, Nat.mod_mod] using hn

end SunOptimalWindow
