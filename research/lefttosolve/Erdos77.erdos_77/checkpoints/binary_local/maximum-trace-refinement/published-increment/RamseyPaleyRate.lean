prelude
import RamseyIntegralTensor
import RamseyPaleyHandle
import Init.Data.List.Nat.Range

namespace Erdos77PaleyRate

open Erdos77PaleyBase Erdos77PaleyCompression
open Erdos77TripleEnergy Erdos77IntegralPacking Erdos77IntegralTensor

private theorem sum_dot (f g : Nat → Int) :
    total 15 (fun i => f i*g i) = Erdos77PaleyHandle.dot f g := by
  change (((((((((((((((0 + (f 0 * g 0)) + (f 1 * g 1)) + (f 2 * g 2)) + (f 3 * g 3)) + (f 4 * g 4)) + (f 5 * g 5)) + (f 6 * g 6)) + (f 7 * g 7)) + (f 8 * g 8)) + (f 9 * g 9)) + (f 10 * g 10)) + (f 11 * g 11)) + (f 12 * g 12)) + (f 13 * g 13)) + (f 14 * g 14)) = ((f 0 * g 0) + ((f 1 * g 1) + ((f 2 * g 2) + ((f 3 * g 3) + ((f 4 * g 4) + ((f 5 * g 5) + ((f 6 * g 6) + ((f 7 * g 7) + ((f 8 * g 8) + ((f 9 * g 9) + ((f 10 * g 10) + ((f 11 * g 11) + ((f 12 * g 12) + ((f 13 * g 13) + ((f 14 * g 14) + 0)))))))))))))))
  omega

private theorem proj_valid (x : Nat) (hx : x ∈ outside) : project x ∈ List.range 7 := by
  have r := List.all_eq_true.mp projection_certificate x hx
  have h : project x < 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp r).1
  exact List.mem_range.mpr h

private theorem entry (i : Nat) (hi : i ∈ List.range 7) :
    Erdos77PaleyHandle.dot (Erdos77PaleyHandle.row i) (Erdos77PaleyHandle.row i) = 9929 ∧
    Erdos77PaleyHandle.dot Erdos77PaleyHandle.handle (Erdos77PaleyHandle.row i) = 9929*149 ∧
    ∀ j, j ∈ List.range 7 → smallHit i j = false →
      Erdos77PaleyHandle.dot (Erdos77PaleyHandle.row i) (Erdos77PaleyHandle.row j) = 0 := by
  have h := List.all_eq_true.mp Erdos77PaleyHandle.finite_gram_certificate.2.1 i hi
  obtain ⟨hp,hj⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp hp
  refine ⟨of_decide_eq_true hn, of_decide_eq_true hm, ?_⟩
  intro j hmem hz
  have t := List.all_eq_true.mp hj j hmem
  simpa [hz] using t

/-- A code is indexed by its words. Different words are separated in at
least one coordinate by disjoint actual old-edge witness sets. -/
theorem rational_rate (s n : Nat) (W : Nat → Nat → Nat)
    (valid : ∀ a, a<n → ∀ j, j<s → W a j ∈ outside)
    (separate : ∀ a, a<n → ∀ b, b<n → a≠b →
      ∃ j, j<s ∧ hit (W a j) (W b j) = false) :
    (n : Int) * (22201:Int)^s ≤ (94047:Int)^s := by
  let v (a j : Nat) := Erdos77PaleyHandle.row (project (W a j))
  let h (_j : Nat) := Erdos77PaleyHandle.handle
  have orth (a : Nat) (ha : a<n) (b : Nat) (hb : b<n) :
      dot (cube s) (tensor s (v a)) (tensor s (v b)) =
        if a=b then (9929:Int)^s else 0 := by
    rw [tensor_dot]
    by_cases eq : a=b
    · subst b; rw [if_pos rfl, ← prod_constant]
      exact prod_congr (fun j hj => (sum_dot _ _).trans (entry _ (proj_valid _ (valid a ha j hj))).1)
    · rw [if_neg eq]
      obtain ⟨j,hj,hsep⟩ := separate a ha b hb eq
      apply prod_zero_of_at s j hj
      rw [sum_dot]
      apply (entry _ (proj_valid _ (valid a ha j hj))).2.2 _ (proj_valid _ (valid b hb j hj))
      cases hp : smallHit (project (W a j)) (project (W b j)) with
      | false => rfl
      | true =>
        have hbad := projection_reflects _ _ (valid a ha j hj) (valid b hb j hj) hp
        simp [hsep] at hbad
  have projection (a : Nat) (ha : a<n) :
      dot (cube s) (tensor s h) (tensor s (v a)) = (9929*149:Int)^s := by
    rw [tensor_dot, ← prod_constant]
    exact prod_congr (fun j hj => (sum_dot _ _).trans (entry _ (proj_valid _ (valid a ha j hj))).2.1)
  have norm : dot (cube s) (tensor s h) (tensor s h) =
      (5*9929^2+2*149^2*9929:Int)^s := by
    rw [tensor_dot, ← prod_constant]
    exact prod_congr (fun _ _ => (sum_dot _ _).trans Erdos77PaleyHandle.finite_gram_certificate.1)
  have pos : 0 < (9929:Int)^s := Int.pow_pos (by decide : 0 < (9929:Int))
  have raw := orthogonal_handle_count (cube s) n (fun a => tensor s (v a)) (tensor s h)
    ((9929:Int)^s) ((9929*149:Int)^s) ((5*9929^2+2*149^2*9929:Int)^s) pos orth projection norm
  have hnorm : (5*9929^2+2*149^2*9929:Int) = 9929*94047 := by decide
  have hnum : (22201:Int) = 149*149 := by decide
  rw [hnorm, Int.mul_pow, Int.mul_pow] at raw
  rw [hnum,Int.mul_pow]
  apply Decidable.byContradiction
  intro bad
  have hlt : (94047:Int)^s < (n:Int)*(149^s*149^s) := by omega
  have hh := Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos pos pos)
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at raw hh
  omega

end Erdos77PaleyRate
#print axioms Erdos77PaleyRate.rational_rate
