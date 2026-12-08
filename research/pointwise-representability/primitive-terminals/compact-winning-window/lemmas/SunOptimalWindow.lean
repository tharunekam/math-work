module
prelude
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.List.Range
public import Init.Data.Array.Lemmas
public import Init.Data.Nat.Bitwise
public import Init.Omega
public import lemmas.SunPowerOrbitsCore

@[expose] public section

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
  decide (modulus % w.m = 0) && SunPowerOrbits.orbit w.m 9 w.nine && SunPowerOrbits.orbit w.m 25 w.twentyFive &&
  w.nine.all fun x => w.twentyFive.all fun y =>
    decide ((A*x+B*y+w.z)%w.m ≠ inputResidue%w.m)

private theorem rejects {A B n b d t : Nat} {w : Rule}
    (hn : n%modulus=inputResidue) (split : n=A*9^b+B*25^d+t)
    (ok : valid A B w=true) (bad : t%w.m=w.z) : False := by
  obtain ⟨rest, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest, orb25⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨level, orb9⟩ := Bool.and_eq_true_iff.mp rest
  have lev : w.m ∣ modulus := Nat.dvd_of_mod_eq_zero (of_decide_eq_true level)
  have nm : n%w.m = inputResidue%w.m := by
    rw [← Nat.mod_mod_of_dvd n lev, hn]
  exact SunPowerOrbits.rejects (K:=1) (by simpa using split) nm bad orb9 orb25
    (by simpa only [Nat.one_mul] using all)

/-- One 24-bit entry stores the modulus and excluded residue of an obstruction. -/
def modulusAt (params i : Nat) : Nat := (params >>> (24*i)) % 4096
def residueAt (params i : Nat) : Nat := (params >>> (24*i+12)) % 4096

/-- Small codes refer to an obstruction. Other codes pack two square roots. -/
def checkCode (params size t code : Nat) : Bool :=
  if code < 128 then
    decide (code < size ∧ t % modulusAt params code = residueAt params code)
  else
    let v := code - 128
    decide (t = (v%128)^2 + (v/128)^2)

def certified (A B params size : Nat) : Prop :=
  ∀ i : Fin size, ∃ w : Rule, valid A B w = true ∧
    w.m = modulusAt params i ∧ w.z = residueAt params i

theorem complete {A B n b d t code params size : Nat}
    (hr : certified A B params size) (hn : n%modulus=inputResidue)
    (split : n=A*9^b+B*25^d+t) (h : checkCode params size t code = true) :
    ∃ x y : Nat, t=x^2+y^2 := by
  unfold checkCode at h
  split at h
  · obtain ⟨hc,hz⟩ := of_decide_eq_true h
    obtain ⟨w,hw,hm,he⟩ := hr ⟨code,hc⟩
    apply False.elim
    apply rejects hn split hw
    simpa only [hm,he] using hz
  · exact ⟨(code-128)%128,(code-128)/128,of_decide_eq_true h⟩

/-- Each 240-bit word certifies sixteen successive candidates. -/
def blockOK (params size word a z : Nat) : Bool :=
  (List.range 16).all fun j =>
    let t := 8*(16*a+j)+z
    decide (limit≤t) || checkCode params size t ((word >>> (15*j))%32768)

theorem extract {t z params size : Nat}
    (h : t%8=z) (ht : t<limit)
    (checked : ∀ a : Fin 116, ∃ w, blockOK params size w a z=true) :
    ∃ code, checkCode params size t code = true := by
  let i := t/8
  have ha : i/16<116 := by dsimp [i]; unfold limit at ht; omega
  obtain ⟨w,hw⟩ := checked ⟨i/16,ha⟩
  have test := List.all_eq_true.mp hw (i%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (decide (limit ≤ 8*(16*(i/16)+i%16)+z) ||
    checkCode params size (8*(16*(i/16)+i%16)+z) ((w >>> (15*(i%16)))%32768))=true at test
  have index : 16*(i/16)+i%16=i := by omega
  have value : 8*i+z=t := by dsimp [i]; omega
  rw [index,value] at test
  exact ⟨_,by simpa only [Nat.not_le.mpr ht, decide_false, Bool.false_or] using test⟩

theorem gapMod {A B n b d t : Nat} (hn : n%8=7) (split : n=A*9^b+B*25^d+t) :
    (A+B+t)%8=7 := by
  have p9 : 9^b%8=1 := by rw [Nat.pow_mod, show 9%8=1 by decide,Nat.one_pow]
  have p25 : 25^d%8=1 := by rw [Nat.pow_mod, show 25%8=1 by decide,Nat.one_pow]
  rw [split] at hn
  simpa only [Nat.add_mod, Nat.mul_mod, p9, p25, Nat.mul_one, Nat.mod_mod] using hn

end SunOptimalWindow
