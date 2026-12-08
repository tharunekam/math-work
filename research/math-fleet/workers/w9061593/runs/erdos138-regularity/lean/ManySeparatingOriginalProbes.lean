import UniformScalarProbe
import SmallOriginalScalarWindow

open scoped Pointwise BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

theorem mark_probe_symmetric {I K : Type*} [Fintype I] [Field K] (v a : I → K) :
    markProbeEval v a=markProbeEval a v := by
  change (∑ i, a i*v i)=∑ i, v i*a i
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- In prime characteristic, at least three quarters of all actual linear
probes separate every nonzero original balanced defect from the scalar band. -/
theorem many_separating_original_probes {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (D : Finset (I → ZMod p)) (N L : ℕ) (count : D.card ≤ N)
    (scale : 4*N*(24*L+1) ≤ p) :
    let Q := scalarWindow p L-scalarWindow p L
    ∃ A : Finset (I → ZMod p), 3*Fintype.card (I → ZMod p) ≤ 4*A.card ∧
      ∀ a ∈ A, ∀ v ∈ D, markProbeEval a v ∈ 6 • Q-6 • Q → v=0 := by
  classical
  intro Q
  let T := 6 • Q-6 • Q
  let B := univ.filter (fun a : I → ZMod p => ∃ v ∈ D.erase 0, markProbeEval v a ∈ T)
  have bad : p*B.card ≤ (D.erase 0).card*T.card*Fintype.card (I → ZMod p) := by
    simpa only [B,ZMod.card] using bad_original_scalar_probes (D.erase 0) T
      (fun _ hv => (mem_erase.mp hv).1)
  have arc : T.card ≤ 24*L+1 := by
    simpa only [T,Q] using original_window_balanced_size p L 6
  have nd : (D.erase 0).card ≤ N := (card_le_card (erase_subset _ _)).trans count
  have ds : 4*((D.erase 0).card*T.card) ≤ p := by
    calc
      _ ≤ 4*(N*(24*L+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul nd arc)
      _ = 4*N*(24*L+1) := by ring
      _ ≤ p := scale
  have bound : p*(4*B.card) ≤ p*Fintype.card (I → ZMod p) := by
    calc
      _ = 4*(p*B.card) := by ring
      _ ≤ 4*((D.erase 0).card*T.card*Fintype.card (I → ZMod p)) := Nat.mul_le_mul_left _ bad
      _ = (4*((D.erase 0).card*T.card))*Fintype.card (I → ZMod p) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ds
  have size : 4*B.card ≤ Fintype.card (I → ZMod p) :=
    (Nat.le_of_mul_le_mul_left bound (Fact.out : p.Prime).pos)
  have allSize := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at allSize
  refine ⟨univ\B,by omega,?_⟩
  intro a ha v hv hb
  by_contra nz
  exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,v,mem_erase.mpr ⟨nz,hv⟩,
    (mark_probe_symmetric v a).symm ▸ hb⟩)

end E138Regularity.PhysicalProbeSampling
