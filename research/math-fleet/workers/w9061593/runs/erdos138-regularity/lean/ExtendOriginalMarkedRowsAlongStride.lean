import ComposeOrdinaryAPPartitions
import SelectPositiveOriginalBox

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher
open scoped BigOperators

/-- Extend a positive planar child to the omitted physical coordinate
using exactly its ordinary stride. Choosing one residue cell preserves
the product of planar mark density and the lower bound on true fibers,
irrespective of correlations between the coordinates. -/
theorem extend_original_marked_rows_along_stride {X : Type} [Fintype X] [DecidableEq X]
    {H r K : ℕ} (rp : 0<r) (kp : 0<K) (room : r*K≤H)
    (T : Finset X) (U : X → Finset (Fin H)) {γ rate : ℝ} (lp : 0≤rate)
    (baseMass : γ*(Fintype.card X:ℝ)≤T.card)
    (fibers : ∀ x ∈ T, rate*(H:ℝ)≤(U x).card) :
    ∃ b N : ℕ, K≤N ∧ N<2*K ∧ ∃ S : Finset (X × Fin N),
      (γ*rate)*(Fintype.card X:ℝ)*N≤S.card ∧
      ∀ z ∈ S, z.1 ∈ T ∧ ∃ j ∈ U z.1, j.val=b+z.2.val*r := by
  classical
  let S₀ := univ.filter (fun z : X × Fin H => z.1 ∈ T ∧ z.2 ∈ U z.1)
  have count : (S₀.card:ℝ)=∑ x ∈ T, ((U x).card:ℝ) := by
    calc
      _ = ∑ z : X × Fin H, if z.1 ∈ T ∧ z.2 ∈ U z.1 then (1:ℝ) else 0 := by
        simp only [Finset.sum_boole,S₀]
      _ = ∑ x : X, if x ∈ T then ((U x).card:ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ T <;> simp [hx,Finset.sum_boole]
      _ = _ := by rw [←Finset.sum_filter]; simp
  have total : (γ*rate)*(Fintype.card (X × Fin H):ℝ)≤S₀.card := calc
    _ = (γ*(Fintype.card X:ℝ))*(rate*(H:ℝ)) := by simp [Fintype.card_prod]; ring
    _ ≤ (T.card:ℝ)*(rate*(H:ℝ)) := mul_le_mul_of_nonneg_right baseMass (mul_nonneg lp (by positivity))
    _ = ∑ _x ∈ T, rate*(H:ℝ) := by simp
    _ ≤ ∑ x ∈ T, ((U x).card:ℝ) := sum_le_sum fibers
    _ = _ := count.symm
  obtain ⟨P,shape⟩ := exists_ordinary_ap_partition rp kp room
  have hp : 0<H := (Nat.mul_pos rp kp).trans_le room
  letI : Nonempty P.Label := ⟨(P.index.symm ⟨0,hp⟩).1⟩
  let B (i : P.Label) := X × Fin (P.length i)
  let place := fun z : (i : P.Label) × B i => (z.2.1,P.index ⟨z.1,z.2.2⟩)
  let e : ((i : P.Label) × B i) ≃ (X × Fin H) :=
    { toFun := place
      invFun := fun z => ⟨(P.index.symm z.2).1,z.1,(P.index.symm z.2).2⟩
      left_inv := by rintro ⟨i,x,k⟩; simp [place]
      right_inv := by rintro ⟨x,k⟩; simp [place] }
  obtain ⟨i,enough⟩ := select_positive_original_box B place e.bijective S₀ total
  let S := univ.filter (fun z : B i => place ⟨i,z⟩ ∈ S₀)
  refine ⟨P.start i,P.length i,(shape i).2.1,(shape i).2.2,S,?_,?_⟩
  · simpa [B,Fintype.card_prod,Nat.cast_mul,mul_assoc] using enough
  · intro z hz
    have hit := (mem_filter.mp (mem_filter.mp hz).2).2
    exact ⟨hit.1,P.index ⟨i,z.2⟩,hit.2,by rw [P.value,(shape i).1]⟩

end E138Regularity.PhysicalProbeSampling
