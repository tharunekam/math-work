import CompleteSparseFamilyPrimeCover
import TrueOriginalFreimanSectionCover

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- All of the true Freiman sections in the supplied original list straighten
on one common, complete and disjoint prime-field progression partition. -/
theorem straighten_original_generator_sections {p : ℕ} [Fact p.Prime]
    (M : List (Finset (ZMod p) × (ZMod p → AddChar (ZMod p) ℂ))) (u r : ℕ) (up : 0<u) (rp : 1≤r)
    (law : ∀ s ∈ M, u ≤ s.1.card ∧ IsAddFreimanHom 6 (s.1 : Set (ZMod p)) Set.univ
      (fun x => AddChar.zmodAddEquiv.symm (s.2 x))) (power : 1 ≤ ((u:ℝ)/p)*(4:ℝ)^r) :
    let η : ℝ := (u:ℝ)/p
    let T := uniformFreimanRank η r
    let R := max 1 ((M.length:ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    ∀ C : ℕ, 0<C → (4*C)^2 ≤ p → 64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
      ∃ (q K : ℕ) (len : Fin (p/K) → ℕ),
        0<q ∧ (q:ZMod p) ≠ 0 ∧ 0<K ∧ Real.exp (Real.log (p:ℝ)/(64*R)) ≤ 2*(K:ℝ) ∧
        (∀ b, K ≤ len b ∧ C*(q*len b) ≤ p ∧ b.val*K+len b ≤ p) ∧
        Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
          (q:ZMod p)*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
        ∀ s ∈ M, ∃ slope : ZMod p, ∀ b, ∃ c : ZMod p, ∀ j : Fin (len b),
          let x := (q:ZMod p)*((b.val*K+j.val:ℕ):ZMod p)
          x ∈ s.1 → AddChar.zmodAddEquiv.symm (s.2 x)=c+j.val • slope := by
  classical
  intro η T R ρ C cp size room
  let A (i : Fin M.length) := (M.get i).1
  let f (i : Fin M.length) (x : ZMod p) := AddChar.zmodAddEquiv.symm ((M.get i).2 x)
  have facts (i : Fin M.length) := law (M.get i) (List.get_mem M i)
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have positive : 0<η := div_pos (by exact_mod_cast up) pp
  have dense (i : Fin M.length) : η ≤ density (A i) := by
    rw [density_eq_card,ZMod.card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (facts i).1) pp.le
  have cover := complete_sparse_family_prime_cover A f (fun i => (facts i).2) positive r rp power
  obtain ⟨_,partition⟩ := cover
  obtain ⟨q,K,len,qp,nz,kp,wide,shape,idx,each⟩ := partition C cp size (by simpa only [Fintype.card_fin] using room)
  refine ⟨q,K,len,qp,nz,kp,by simpa only [Fintype.card_fin] using wide,shape,idx,?_⟩
  intro s hs
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp hs
  subst s
  exact each i (dense i)

end E138Regularity.PhysicalProbeSampling
