import InheritedRectangleBoundaryLoss
import EntireRebasedRectangleLift

namespace E138Regularity.Higher
open Finset Classical

/-- At an ordinary rebase p'≤24K, the prescribed drift cost C gives a
uniform explicit original loss of at most 48n/C. Every child with a
retained original mark lifts in full. The same budget makes its step
times the common minimum width fit the omitted coordinate. -/
theorem genuine_rebase_with_boundary_budget {I : Type*} [Fintype I] [DecidableEq I]
    {p K C : ℕ} [NeZero p] (kp : 0<K) (cost : 24 ≤ C) (host : p ≤ 24*K)
    (len : I → ℕ) (width : ∀ i, K ≤ len i) (fits : ∀ i, len i ≤ p)
    (S : Finset ((i : I) → Fin (len i))) :
    let R := p/C
    ∃ bad : Finset ((i : I) → Fin (len i)), bad ⊆ S ∧
      C*bad.card ≤ 48*Fintype.card I*Fintype.card ((i : I) → Fin (len i)) ∧
      (∀ q L : ℕ, C*(q*L) ≤ p → q*L ≤ K) ∧
      ∀ (q : ℕ) (child : I → ℕ) (a : I → ZMod p) (j₀ : (i : I) → Fin (child i)),
        (∀ i (j : Fin (child i)), j.val*q ≤ R) →
        ∀ x ∈ S \ bad, (∀ i, (x i).val=(a i+(q:ZMod p)*((j₀ i).val : ZMod p)).val) →
        ∃ s : I → ℕ, (∀ i, (s i : ZMod p)=a i) ∧
          ∀ j : (i : I) → Fin (child i), ∀ i, s i+(j i).val*q < len i ∧
            (a i+(q:ZMod p)*((j i).val : ZMod p)).val=s i+(j i).val*q := by
  intro R
  let bad := S.filter (fun x => ∃ i, (x i).val<R ∨ len i ≤ (x i).val+R)
  let v := Fintype.card ((i : I) → Fin (len i))
  have small : bad.card*K ≤ Fintype.card I*(2*R)*v :=
    OMA.OriginalChartCover.faithful_parent_boundary_cost len S R K width
  have range : C*R ≤ p := Nat.mul_div_le p C
  have comparison : (C*bad.card)*K ≤ (48*Fintype.card I*v)*K := by
    calc
      _ = C*(bad.card*K) := by ring
      _ ≤ C*(Fintype.card I*(2*R)*v) := Nat.mul_le_mul_left _ small
      _ = (2*Fintype.card I*v)*(C*R) := by ring
      _ ≤ (2*Fintype.card I*v)*(24*K) := Nat.mul_le_mul_left _ (range.trans host)
      _ = _ := by ring
  have charged : C*bad.card ≤ 48*Fintype.card I*v := by
    by_contra! h
    exact (not_lt_of_ge comparison) (Nat.mul_lt_mul_of_pos_right h kp)
  refine ⟨bad,filter_subset _ _,charged,?_,?_⟩
  · intro q L span
    have cap := (Nat.mul_le_mul_right (q*L) cost).trans (span.trans host)
    omega
  · intro q child a j₀ drift x hx same
    obtain ⟨original,notBad⟩ := mem_sdiff.mp hx
    have clear (i : I) : R ≤ (x i).val ∧ (x i).val+R < len i := by
      have denied : ¬ ((x i).val<R ∨ len i ≤ (x i).val+R) :=
        fun h => notBad (mem_filter.mpr ⟨original,i,h⟩)
      omega
    exact lift_entire_rebased_rectangle child len a j₀ fits drift
      (fun i => same i ▸ (clear i).1) (fun i => same i ▸ (clear i).2)

end E138Regularity.Higher
