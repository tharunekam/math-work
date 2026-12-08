import CommonFrequencyDomain
import TrueOriginalLineFreimanSix

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

private theorem same_original_axis {n p : ℕ} [Fact p.Prime] (e : Equiv.Perm (Fin (n+1)))
    (t : Fin n → ZMod p) (x : ZMod p) :
    Function.update (frequencyCoordinate e (t,0)) (e.symm 0) x=frequencyCoordinate e (t,x) := by
  classical
  funext j
  by_cases eq : j=e.symm 0
  · subst j
    simp [frequency_coordinate_apply,Function.comp_apply]
  · have ne : e j≠0 := by
      intro zero
      exact eq (e.injective (by simpa using zero))
    obtain ⟨k,ek⟩ := Fin.exists_succ_eq_of_ne_zero ne
    simp [Function.update_of_ne eq,frequency_coordinate_apply,Function.comp_apply,←ek]

noncomputable def originalGeneratorTrim (Γ α : ℝ) :=
  α/2*((Γ*(α/2))^1062/(3*(2:ℝ)^290))

theorem trim_true_original_generator_axis {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q))
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (hit : (scalarWindow q L).Nonempty) (S : Finset (Fin (n+1) → ZMod p))
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (e : Equiv.Perm (Fin (n+1)))
    {η γ α : ℝ} (ep : 0 < η) (gp : 0 < γ) (ap : 0<α) (unit : η^4096*γ^2 ≤ 1)
    (size : α*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ S.card)
    (visible : ∀ x ∈ S, let μ := originalMarkWeight A F x
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) (ξ x)‖) :
    ∃ D ⊆ S, originalGeneratorTrim (η^4096*γ^2) α*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ D.card ∧
      FrequencyLines ξ e D := by
  classical
  let E := frequencyCoordinate (p:=p) e
  let Γ := η^4096*γ^2
  let β := (Γ*(α/2))^1062/(3*(2:ℝ)^290)
  let P (t : Fin n → ZMod p) (D : Finset (ZMod p)) := IsAddFreimanHom 6
    (D : Set (ZMod p)) Set.univ (fun x => AddChar.zmodAddEquiv.symm (ξ (E (t,x))))
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have Γp : 0 < Γ := mul_pos (pow_pos ep _) (pow_pos gp _)
  apply trim_dense_coordinate E S P ap.le (show 0 ≤ β by dsimp only [β]; positivity) size
  · intro t
    simpa only [P,coe_empty] using isAddFreimanHom_empty (n:=6) (B:=(Set.univ:Set (ZMod p)))
      (f:=fun x => AddChar.zmodAddEquiv.symm (ξ (E (t,x))))
  · intro t occ
    let H := frequencyFiber E S t
    have dense : α/2 ≤ density H := by
      rw [density_eq_card,ZMod.card]
      exact (le_div_iff₀ pp).mpr (by simpa only [ZMod.card,H] using occ)
    have hn : H.Nonempty := by
      apply card_pos.mp
      have h := (mul_pos (by positivity : 0<α/2) pp).trans_le (by simpa only [ZMod.card,H] using occ)
      exact_mod_cast h
    have row (x : ZMod p) (hx : x ∈ H) := visible (E (t,x)) (mem_filter.mp hx).2
    obtain ⟨D,sub,_,law,cost⟩ := true_original_line_generator_freiman A F (E (t,0)) (e.symm 0) u a b L hit
      H hn (fun x => ξ (E (t,x))) ep gp unit (fun x hx => by rw [same_original_axis]; exact row x hx)
    refine ⟨D,sub,law,?_⟩
    change β*(Fintype.card (ZMod p):ℝ) ≤ D.card
    rw [ZMod.card,show β*(p:ℝ)=((Γ*(α/2))^1062*p)/(3*(2:ℝ)^290) by dsimp only [β]; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    have bound := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg Γp.le (by positivity)) (mul_le_mul_of_nonneg_left dense Γp.le) 1062)
      pp.le).trans cost
    simpa only [mul_comm (3*(2:ℝ)^290)] using bound

end E138Regularity.PhysicalProbeSampling
