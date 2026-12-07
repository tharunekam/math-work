import WilsonBareActionSmear

namespace W9061591.WilsonBoxCount
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set
open scoped BigOperators

def InBox {l : ℕ+} {n : ℕ} (k : ℕ) (x : Fin n → Site l) : Prop :=
  ∀ i j, -(k:ℤ) ≤ (x i j).valMinAbs ∧ (x i j).valMinAbs ≤ k

private def encode {l : ℕ+} {n k : ℕ} (x : {x : Fin n → Site l // InBox k x}) (i : Fin n) (j : Axis) :
    Fin (2*k+1) :=
  ⟨((x.val i j).valMinAbs+(k:ℤ)).toNat,by have h := x.property i j; omega⟩

private theorem encode_injective {l : ℕ+} {n k : ℕ} :
    Function.Injective (@encode l n k) := by
  intro x y h
  apply Subtype.ext
  funext i j
  apply ZMod.injective_valMinAbs
  have eq := congrArg Fin.val (congrFun (congrFun h i) j)
  change ((x.val i j).valMinAbs+(k:ℤ)).toNat = ((y.val i j).valMinAbs+(k:ℤ)).toNat at eq
  have hx := x.property i j
  have hy := y.property i j
  omega

theorem local_card_bound (l : ℕ+) (n k : ℕ) :
    Nat.card {x : Fin n → Site l // InBox k x} ≤ (2*k+1)^(4*n) := by
  calc
    _ ≤ Nat.card (Fin n → Axis → Fin (2*k+1)) := Nat.card_le_card_of_injective _ encode_injective
    _ = _ := by simp only [Axis,Nat.card_fun,Nat.card_fin,pow_mul]

theorem grid_in_box {g : GaugeGroup} (C : WilsonFamily g) (N p n r : ℕ)
    (x : Fin n → Site (C.period p*C.denominator N))
    (bound : ‖WithLp.toLp 2 (fun i => C.place N p (x i))‖ ≤ (r:ℝ)) :
    InBox (r*(C.denominator N).val) x := by
  intro i j
  let d : ℝ := (C.denominator N).val
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (C.denominator N).property
  have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (fun i => C.place N p (x i))) i
  have h2 := PiLp.norm_apply_le (C.place N p (x i)) j
  have h : |d⁻¹*(((x i j).valMinAbs:ℤ):ℝ)| ≤ (r:ℝ) := by
    change ‖(C.place N p (x i)).ofLp j‖ ≤ (r:ℝ)
    exact (h2.trans h1).trans bound
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul] at h
  have small := (div_le_iff₀ hd).mp (show |(((x i j).valMinAbs:ℤ):ℝ)|/d ≤ (r:ℝ) from h)
  obtain ⟨lo,hi⟩ := abs_le.mp small
  dsimp only [d] at lo hi
  constructor
  · exact_mod_cast lo
  · exact_mod_cast hi

end W9061591.WilsonBoxCount
