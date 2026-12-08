prelude
import WitegForest
import WitegBudgetArithmetic
import WitegTailFraction
import Init.ByCases
import Init.Data.AC
import Init.Data.Nat.Lemmas

namespace WitegForest.ConfigBudget
open WitegForest Fraction

def kLimit (Z : Nat) := max 100 (Z.log2+13)
def iLimit (w Z : Nat) := max 5 ((Z.log2+13)/w.log2)
def powers (w Z : Nat) := (List.range (iLimit w Z+1)).map (w ^ ·)
def inverseSum (w Z : Nat) : Fraction :=
  (powers w Z).foldl (fun a p => a.add ⟨1,p⟩) ⟨0,1⟩
def infinite (w : Nat) : Fraction := ⟨w,w-1⟩
def raw (w Z : Nat) : Fraction :=
  ((⟨2*w,(w-1)*(Z-1)⟩ : Fraction).add
    ((⟨2,1⟩ : Fraction).mul ((infinite w).sub (inverseSum w Z)))).add
    ((⟨2,2^(kLimit Z)⟩ : Fraction).mul (inverseSum w Z))
def correction (Z : Nat) : Mode → Fraction
  | .ordinary => ⟨0,1⟩
  | .parity => ⟨4,3*Z⟩
  | .sixHoles => ⟨1365,1024*Z⟩

/-- The actual arithmetic guard in each stored configuration. -/
theorem valid_iff (w e : Nat) (mode : Mode) :
    (makeConfig w e mode).valid = true ↔
      1 < w ∧ 1 < 2^e ∧ ((infinite w).lt (inverseSum w (2^e))) = false ∧
      (correction (2^e) mode).lt (raw w (2^e)) = true ∧
      ((raw w (2^e)).sub (correction (2^e) mode)).lt one = true := by
  change (decide (w>1) && decide (2^e>1) && !((infinite w).lt (inverseSum w (2^e))) &&
    (correction (2^e) mode).lt (raw w (2^e)) &&
    ((raw w (2^e)).sub (correction (2^e) mode)).lt one) = true ↔ _
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,and_assoc]

private theorem pos_mul {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.mul b).den := (mul_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos

private theorem pos_add {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.add b).den := (add_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos

private theorem pos_sub {a b : Fraction} (h : 0 < a.den) (h' : 0 < b.den) :
    0 < (a.sub b).den := (sub_rep (n:=a.num) (d:=a.den) (m:=b.num) (f:=b.den)
      ⟨h,h,rfl⟩ ⟨h',h',rfl⟩).stored_pos

private theorem inverse_sum_values (w Z : Nat) (hw : 0 < w) :
    0 < (inverseSum w Z).den ∧ value (inverseSum w Z) = reciprocalSum (powers w Z) := by
  have hp (p : Nat) (h : p ∈ powers w Z) : 0 < p := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos hw
  have r := inverse_fold (powers w Z) ⟨0,1⟩ hp (by decide)
  have z : value ⟨0,1⟩ = 0 := by decide +kernel
  simpa only [inverseSum,z,Rat.zero_add] using r

def budgetValue (w Z : Nat) : Rat :=
  value ⟨2*w,(w-1)*(Z-1)⟩ +
    value ⟨2,1⟩ * (value (infinite w) - reciprocalSum (powers w Z)) +
    value ⟨2,2^(kLimit Z)⟩ * reciprocalSum (powers w Z)

/-- The upper multiplier used by the search is exactly the reciprocal of one
minus its corrected sum. The Boolean guard supplies every order needed for
natural subtraction. -/
theorem corrected_budget (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    0 < (makeConfig w e mode).tailCap.den ∧
      value (makeConfig w e mode).tailCap =
        (1 - (budgetValue w Z - value (correction Z mode)))⁻¹ := by
  let Z := 2^e
  obtain ⟨hw,hZ,order,corr,small⟩ := (valid_iff w e mode).mp ok
  change (infinite w).lt (inverseSum w Z) = false at order
  change (correction Z mode).lt (raw w Z) = true at corr
  change ((raw w Z).sub (correction Z mode)).lt one = true at small
  have hwp : 0 < w-1 := by omega
  have hzp : 0 < Z-1 := by change 0 < 2^e-1; omega
  have hi : 0 < (infinite w).den := hwp
  obtain ⟨hs,es⟩ := inverse_sum_values w Z (by omega)
  have diffPos := pos_sub hi hs
  have a : 0 < (⟨2*w,(w-1)*(Z-1)⟩ : Fraction).den := Nat.mul_pos hwp hzp
  have b : 0 < (⟨2,1⟩ : Fraction).den := by decide
  have c : 0 < (⟨2,2^(kLimit Z)⟩ : Fraction).den := Nat.two_pow_pos _
  have rawPos : 0 < (raw w Z).den := pos_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs)
  have corPos : 0 < (correction Z mode).den := by cases mode <;> simp [correction,Z,Nat.two_pow_pos]
  have o : (inverseSum w Z).num*(infinite w).den ≤ (infinite w).num*(inverseSum w Z).den := by
    simpa only [Fraction.lt,decide_eq_false_iff_not,Nat.not_lt] using order
  have oc : (correction Z mode).num*(raw w Z).den ≤ (raw w Z).num*(correction Z mode).den :=
    Nat.le_of_lt (by simpa only [Fraction.lt,decide_eq_true_eq] using corr)
  have rv : value (raw w Z) = budgetValue w Z := by
    unfold raw budgetValue
    rw [value_add (pos_add a (pos_mul b diffPos)) (pos_mul c hs),value_add a (pos_mul b diffPos),
      value_mul b diffPos,value_mul c hs,value_sub hi hs o,es]
  change 0 < (tailMultiplier ((raw w Z).sub (correction Z mode))).den ∧
    value (tailMultiplier ((raw w Z).sub (correction Z mode))) = _
  have result := tailMultiplier_value small
  rw [value_sub rawPos corPos oc,rv] at result
  exact result

end WitegForest.ConfigBudget
