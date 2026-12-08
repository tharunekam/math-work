import SelectPositiveOriginalBox
import Mathlib.Algebra.Group.Equiv.Basic

namespace E138Regularity.PhysicalProbeSampling
open Finset
open scoped BigOperators

/-- Some common translate retains the average number of true heights,
even when every direction has a different height set. The translates
may be sampled with multiplicity by an arbitrary finite index type. -/
theorem common_original_height_translate {G X H : Type*} [AddCommGroup G]
    [Fintype G] [Fintype X] [Fintype H] [DecidableEq G] [DecidableEq X]
    (A : Finset X) (U : X → Finset G) (s : H → G) (δ : ℝ)
    (dense : ∀ x ∈ A, δ*(Fintype.card G:ℝ)≤(U x).card) :
    ∃ b : G, δ*(A.card:ℝ)*(Fintype.card H:ℝ)≤
      ((univ.filter (fun w : X × H => w.1 ∈ A ∧ b+s w.2 ∈ U w.1)).card:ℝ) := by
  classical
  let φ (b : G) (w : X × H) : ℝ := if w.1 ∈ A ∧ b+s w.2 ∈ U w.1 then 1 else 0
  have row (x : X) (k : H) :
      (∑ b : G, φ b (x,k))=if x ∈ A then ((U x).card:ℝ) else 0 := by
    by_cases hx : x ∈ A
    · simp only [φ,hx,true_and,if_true]
      let f (b : G) : ℝ := if b ∈ U x then 1 else 0
      change (∑ b, f (b+s k))=_
      calc
        _ = ∑ b, f b := (Equiv.addRight (s k)).bijective.sum_comp f
        _ = _ := by simp [f,Finset.sum_boole]
    · simp [φ,hx]
  have lower (w : X × H) :
      (if w.1 ∈ A then δ*(Fintype.card G:ℝ) else 0)≤∑ b, φ b w := by
    obtain ⟨x,k⟩ := w
    rw [row]
    by_cases hx : x ∈ A <;> simp [hx,dense x]
  have vol : (∑ w : X × H, if w.1 ∈ A then δ*(Fintype.card G:ℝ) else 0)=
      (Fintype.card G:ℝ)*(δ*(A.card:ℝ)*(Fintype.card H:ℝ)) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x : X, if x ∈ A then (Fintype.card H:ℝ)*(δ*(Fintype.card G:ℝ)) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [hx]
      _ = ∑ _x ∈ univ.filter (fun x => x ∈ A), (Fintype.card H:ℝ)*(δ*(Fintype.card G:ℝ)) := by
        rw [sum_filter]
      _ = _ := by simp <;> ring
  have total := Finset.sum_le_sum (s:=univ) (fun w _ => lower w)
  rw [vol,Finset.sum_comm (f:=fun w b => φ b w)] at total
  by_contra! bad
  have fail (b : G) : (∑ w, φ b w)<δ*(A.card:ℝ)*(Fintype.card H:ℝ) := by
    simpa only [φ,Finset.sum_boole] using bad b
  have strict := Finset.sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun b _ => fail b)
  have impossible : (∑ b, ∑ w, φ b w)<(Fintype.card G:ℝ)*(δ*(A.card:ℝ)*(Fintype.card H:ℝ)) := by
    simpa using strict
  exact total.not_gt impossible

end E138Regularity.PhysicalProbeSampling
