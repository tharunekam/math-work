import OriginalOneSixthFreimanFibers
import OriginalThreeSiteMultiaffineReduction

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial E138Regularity.Higher

noncomputable def physicalPrimeRow {I : Type*} [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (S : Finset (I → Fin p)) (u : I → Fin p) (i : I) : Finset (ZMod p) :=
  univ.filter (fun z => Function.update u i ((ZMod.finEquiv p).symm z)∈S)

theorem true_prime_three_site_identity {I : Type*} [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (S : Finset (I → Fin p)) (g : (I → Fin p) → ZMod p) (u : I → Fin p) (i : I)
    (s t : Fin p) (hu : u∈S) (hs : Function.update u i s∈S) (ht : Function.update u i t∈S)
    (law : IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
      (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z))))
    (large : 2*p+10<12*(physicalPrimeRow S u i).card) :
    let c := ZMod.finEquiv p
    (c t-c s)*g u=(c t-c (u i))*g (Function.update u i s)+(c (u i)-c s)*g (Function.update u i t) := by
  intro c
  obtain ⟨a,b,affine⟩ := original_six_freiman_affine_of_card (physicalPrimeRow S u i) _ law large
  have onLine (v : Fin p) (hv : Function.update u i v∈S) :
      g (Function.update u i v)=a*c v+b := by
    have member : c v∈physicalPrimeRow S u i := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [c,RingEquiv.symm_apply_apply] using hv⟩
    simpa only [c,RingEquiv.symm_apply_apply] using affine (c v) member
  have self : Function.update u i (u i)=u := Function.update_eq_self _ _
  have source : g u=a*c (u i)+b := by
    simpa only [self] using onLine (u i) (self.symm ▸ hu)
  rw [source,onLine s hs,onLine t ht]
  ring

/-- A cardinal hypothesis replaces every three-site interpolation
obligation: each relevant genuine physical fiber may have any support
of size greater than (2p+10)/12. The outcome is one fixed polynomial in
the true prime coordinates, valid on the entire retained family. -/
theorem genuine_prime_model_on_one_sixth_rows {I : Type*} [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (S T : Finset (I → Fin p)) (g : (I → Fin p) → ZMod p)
    (labels : List (I × Fin p × Fin p)) (reference : I → Fin p)
    (covered : ∀ i, i∈labels.map Prod.fst) (separate : (labels.map Prod.fst).Nodup)
    (distinct : ∀ a∈labels, a.2.1≠a.2.2) (marked : ∀ w∈T, OriginalAnchorCube S labels w)
    (law : ∀ i (u : I → Fin p), u∈S →
      IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
        (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z))))
    (large : ∀ i (u : I → Fin p), u∈S → 2*p+10<12*(physicalPrimeRow S u i).card) :
    ∃ P : MvPolynomial I (ZMod p), (∀ i, P.degreeOf i≤1) ∧
      ∀ w∈T, MvPolynomial.eval (fun i => ZMod.finEquiv p (w i)) P=g w := by
  apply global_model_from_genuine_anchor_rows (ZMod.finEquiv p) g S T labels reference covered separate
    (fun a ha eq => distinct a ha ((ZMod.finEquiv p).injective eq)) marked
  intro a _ u hu hs ht
  exact true_prime_three_site_identity S g u a.1 a.2.1 a.2.2 hu hs ht (law _ _ hu) (large _ _ hu)

end E138Regularity.PhysicalProbeSampling
