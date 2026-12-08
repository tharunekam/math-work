import WitegTerminalCoverage
import WitegTerminalCap
import WitegSmoothTail
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Relating terminal costs to the finite strips of the omitted geometric sum. -/
namespace WitegTerminalMass

open WitegTerminalCoverage
open WitegSmoothTail

def weight (r s : ℚ) (x : Exponents) : ℚ :=
  2 * (1/2 : ℚ)^x.1 * r^x.2.1 * s^x.2.2

theorem cost_eq_weight {w z p : ℕ} (hw : 2 < w) (hz : w < z) (h : terminal w z p) :
    WitegTerminalCap.cost p = weight (1/(w:ℚ)) (1/(z:ℚ)) (exponents w z p) := by
  let x := exponents w z p
  have hnat : p+1 = 2^x.1 * w^x.2.1 * z^x.2.2 := reconstruct hw hz h
  have hrat : (p:ℚ)+1 = (2:ℚ)^x.1 * (w:ℚ)^x.2.1 * (z:ℚ)^x.2.2 := by
    exact_mod_cast hnat
  change 2 / ((p:ℚ)+1) = 2*(1/2:ℚ)^x.1*(1/(w:ℚ))^x.2.1*(1/(z:ℚ))^x.2.2
  rw [hrat]
  simp [div_eq_mul_inv, mul_inv_rev, inv_pow, mul_assoc, mul_comm, mul_left_comm]

private def addCoord (o x : Exponents) : Exponents :=
  (o.1+x.1, o.2.1+x.2.1, o.2.2+x.2.2)

private def box (o : Exponents) (a b c : ℕ) : Finset Exponents :=
  (((Finset.range a).product ((Finset.range b).product (Finset.range c))).image (addCoord o))

private theorem mem_box {x o : Exponents} {a b c : ℕ}
    (hk : o.1 ≤ x.1 ∧ x.1 < o.1+a)
    (hi : o.2.1 ≤ x.2.1 ∧ x.2.1 < o.2.1+b)
    (hj : o.2.2 ≤ x.2.2 ∧ x.2.2 < o.2.2+c) : x ∈ box o a b c := by
  refine Finset.mem_image.mpr ⟨(x.1-o.1,x.2.1-o.2.1,x.2.2-o.2.2), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_product.mpr ?_⟩
    exact ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩
  · apply Prod.ext
    · dsimp [addCoord]; omega
    · apply Prod.ext <;> dsimp [addCoord] <;> omega

private theorem geom_sum (r : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range n, r^i = geom r n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [Finset.sum_range_succ, ih, geom]

private theorem weight_box (r s : ℚ) (o : Exponents) (a b c : ℕ) :
    ∑ x ∈ box o a b c, weight r s x =
    weight r s o * geom (1/2) a * geom r b * geom s c := by
  classical
  unfold box
  rw [Finset.sum_image]
  · have term (k i j : ℕ) : weight r s (addCoord o (k,i,j)) =
        ((weight r s o * (1/2:ℚ)^k) * r^i) * s^j := by
      simp only [weight, addCoord, pow_add]
      ring
    simp only [Finset.sum_product, term, ← Finset.mul_sum, ← Finset.sum_mul, geom_sum]
  · intro x _ y _ hxy
    have hk := congrArg Prod.fst hxy
    have hi := congrArg (fun v : Exponents => v.2.1) hxy
    have hj := congrArg (fun v : Exponents => v.2.2) hxy
    dsimp [addCoord] at hk hi hj
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem union_sum_le (A B : Finset Exponents) (f : Exponents → ℚ)
    (positive : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  classical
  have heq := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnon : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => positive x
  linarith

/-- Every genuinely omitted terminal is in one of three finite rectangles.
Their extents can depend on the donor set.  The final budget is independent
of all those extents and uses a lower bound Z for the actual prime z. -/
theorem omitted_mass_le {w z Z K I : ℕ} (hw : 2 < w) (hz : w < z)
    (hZ : 1 < Z) (hZz : Z ≤ z) (donors : Finset ℕ)
    (supported : ∀ p ∈ donors, terminal w z p)
    (evenSucc : ∀ p ∈ donors, 2 ∣ p+1)
    (hidden : ∀ p ∈ donors, omitted K I (exponents w z p)) :
    ∑ p ∈ donors, WitegTerminalCap.cost p ≤
      2*(1/(1-1/(w:ℚ)))*((1/(Z:ℚ))/(1-1/(Z:ℚ)))
        + 2*(1/(1-1/(w:ℚ))-geom (1/(w:ℚ)) (I+1))
        + 2*(1/2 : ℚ)^K*geom (1/(w:ℚ)) (I+1) := by
  let e := exponents w z
  let m := donors.sup (fun p => max (e p).1 (max (e p).2.1 (e p).2.2)) + 1
  let a := box (1,0,1) m m m
  let b := box (1,I+1,0) m m 1
  let c := box (K+1,0,0) m (I+1) 1
  let r := 1/(w:ℚ)
  let s := 1/(Z:ℚ)
  let t := 1/(z:ℚ)
  have wh : (1:ℚ) < w := by exact_mod_cast (show 1 < w by omega)
  have Zh : (1:ℚ) < Z := by exact_mod_cast hZ
  obtain ⟨t0, hts, s1⟩ := reciprocal_rate Zh (by exact_mod_cast hZz : (Z:ℚ) ≤ z)
  obtain ⟨r0, _, r1⟩ := reciprocal_rate wh (le_refl (w:ℚ))
  have s0 : 0 ≤ s := t0.trans hts
  have pos (x : Exponents) : 0 ≤ weight r s x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by decide) (pow_nonneg (by decide) _))
      (pow_nonneg r0 _)) (pow_nonneg s0 _)
  have covered : ∀ p ∈ donors, e p ∈ a ∪ b ∪ c := by
    intro p hp
    have bound := Finset.le_sup (f := fun p => max (e p).1 (max (e p).2.1 (e p).2.2)) hp
    have hk : 0 < (e p).1 := positive_binary_index (w:=w) (z:=z) (evenSucc p hp)
    have hh : omitted K I (e p) := hidden p hp
    rcases hh with hj | ⟨hj,hi⟩ | ⟨hj,hi,hk'⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply mem_box <;> dsimp [m] <;> omega
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply mem_box <;> dsimp [m] <;> omega
    · apply Finset.mem_union_right
      apply mem_box <;> dsimp [m] <;> omega
  have bound := sum_le_index_cover hw hz donors (a ∪ b ∪ c) supported covered
    (weight r s) (fun x _ => pos x)
  have decomp := (union_sum_le (a ∪ b) c (weight r s) pos).trans
    (add_le_add_right (union_sum_le a b (weight r s) pos) _)
  calc
    _ ≤ ∑ p ∈ donors, weight r s (e p) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [cost_eq_weight hw hz (supported p hp)]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 hts _) _
      exact mul_nonneg (mul_nonneg (by decide) (pow_nonneg (by decide) _)) (pow_nonneg r0 _)
    _ ≤ _ := bound
    _ ≤ _ := decomp
    _ = geom (1/2) m * geom r m * (s * geom s m)
        + geom (1/2) m * (r^(I+1) * geom r m)
        + ((1/2:ℚ)^K * geom (1/2) m) * geom r (I+1) := by
      simp only [a,b,c,weight_box,weight, pow_succ, pow_zero, pow_one, geom, mul_zero,
        zero_add, mul_one, one_mul]
      ring
    _ ≤ _ := omitted_boxes_le r0 r1 s0 s1 I K m m m m m m

#print axioms mem_box
#print axioms geom_sum
#print axioms weight_box
#print axioms union_sum_le
#print axioms cost_eq_weight
#print axioms omitted_mass_le
end WitegTerminalMass
