module

public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic

/-!
Maximum-sum dissociated bases for the finite-threshold reduction of Erdős 963.
The representation is written with disjoint positive and negative support.
-/

@[expose] public section
namespace JSP801
open Finset

/-- A signed sum with coefficients in {-1,0,1}, with its supports exposed. -/
def TernaryRep (D : Finset ℤ) (x : ℤ) : Prop :=
  ∃ P Q : Finset ℤ, P ⊆ D ∧ Q ⊆ D ∧ Disjoint P Q ∧ x = P.sum id - Q.sum id

/-- Optimize the cardinality first and then the sum at that cardinality. -/
structure MaximumSumBasis (A D : Finset ℤ) : Prop where
  subset : D ⊆ A
  dissociated : AddDissociated (D : Set ℤ)
  max_card : ∀ B ⊆ A, AddDissociated (B : Set ℤ) → B.card ≤ D.card
  max_sum : ∀ B ⊆ A, AddDissociated (B : Set ℤ) → B.card = D.card → B.sum id ≤ D.sum id

theorem exists_maximumSumBasis (A : Finset ℤ) : ∃ D, MaximumSumBasis A D := by
  classical
  let pool := A.powerset.filter fun B : Finset ℤ ↦ AddDissociated (B : Set ℤ)
  have qualify (B : Finset ℤ) : B ∈ pool ↔ B ⊆ A ∧ AddDissociated (B : Set ℤ) := by
    simp [pool]
  have ne : pool.Nonempty := ⟨∅, (qualify _).mpr ⟨empty_subset _, by simp⟩⟩
  obtain ⟨D₀, h₀, card₀⟩ := pool.exists_max_image Finset.card ne
  let top := pool.filter fun B ↦ B.card = D₀.card
  have ne' : top.Nonempty := ⟨D₀, mem_filter.mpr ⟨h₀,rfl⟩⟩
  obtain ⟨D, hD, sumD⟩ := top.exists_max_image (fun B ↦ B.sum id) ne'
  obtain ⟨hpool, hcard⟩ := mem_filter.mp hD
  obtain ⟨hsub, hd⟩ := (qualify _).mp hpool
  refine ⟨D,hsub,hd,?_,?_⟩
  · intro B hBA hB
    exact hcard ▸ card₀ B ((qualify B).mpr ⟨hBA,hB⟩)
  · intro B hBA hB hc
    exact sumD B (mem_filter.mpr ⟨(qualify B).mpr ⟨hBA,hB⟩,hc.trans hcard⟩)

private theorem representation_from_collision {x : ℤ} {D S T : Finset ℤ}
    (hs : S ⊆ insert x D) (ht : T ⊆ insert x D) (hdis : Disjoint S T)
    (eq : S.sum id = T.sum id) (hx : x ∈ S) : TernaryRep D x := by
  classical
  have hn : x ∉ T := disjoint_left.mp hdis hx
  refine ⟨T, S.erase x, (subset_insert_iff_of_notMem hn).mp ht,
    subset_insert_iff.mp hs, hdis.symm.mono_right (erase_subset _ _), ?_⟩
  have he := Finset.sum_erase_add S id hx
  change (S.erase x).sum id + x = S.sum id at he
  omega

/-- Loss of dissociation upon adding x supplies an explicit signed representation. -/
theorem ternaryRep_of_dependent_insert {D : Finset ℤ} {x : ℤ}
    (hD : AddDissociated (D : Set ℤ)) (h : ¬ AddDissociated ((insert x D : Finset ℤ) : Set ℤ)) :
    TernaryRep D x := by
  classical
  obtain ⟨S,T,hs,ht,hdis,hne,eq⟩ := not_addDissociated_iff_exists_disjoint.mp h
  rw [Finset.coe_subset] at hs ht
  by_cases hxs : x ∈ S
  · exact representation_from_collision hs ht hdis eq hxs
  by_cases hxt : x ∈ T
  · exact representation_from_collision ht hs hdis.symm eq.symm hxt
  have hsD := (subset_insert_iff_of_notMem hxs).mp hs
  have htD := (subset_insert_iff_of_notMem hxt).mp ht
  exact False.elim (hne (hD (Finset.coe_subset.mpr hsD) (Finset.coe_subset.mpr htD) eq))

/-- The converse when x is exterior. -/
theorem dependent_insert_of_ternaryRep {D : Finset ℤ} {x : ℤ}
    (hx : x ∉ D) (rep : TernaryRep D x) :
    ¬ AddDissociated ((insert x D : Finset ℤ) : Set ℤ) := by
  classical
  obtain ⟨P,Q,hP,hQ,_,eq⟩ := rep
  intro hd
  have hxQ : x ∉ Q := fun h ↦ hx (hQ h)
  have e : insert x Q = P := by
    apply hd (Finset.coe_subset.mpr (Finset.insert_subset_insert _ hQ))
      (Finset.coe_subset.mpr (hP.trans (Finset.subset_insert _ _)))
    change (insert x Q).sum id = P.sum id
    rw [Finset.sum_insert hxQ]
    change x + Q.sum id = P.sum id
    omega
  exact hx (hP (e ▸ Finset.mem_insert_self x Q))

/-- Any exterior value of a maximum-cardinality basis has a ternary representation. -/
theorem MaximumSumBasis.represents {A D : Finset ℤ} (basis : MaximumSumBasis A D)
    {x : ℤ} (hxA : x ∈ A) (hxD : x ∉ D) : TernaryRep D x := by
  apply ternaryRep_of_dependent_insert basis.dissociated
  intro hi
  have h := basis.max_card _ (Finset.insert_subset hxA basis.subset) hi
  rw [Finset.card_insert_of_notMem hxD] at h
  omega

/-- If every representation of x needs b, the maximum-sum basis forces x<b. -/
theorem MaximumSumBasis.lt_of_required {A D : Finset ℤ} (basis : MaximumSumBasis A D)
    {x b : ℤ} (hxA : x ∈ A) (hxD : x ∉ D) (hb : b ∈ D)
    (required : ¬ TernaryRep (D.erase b) x) : x < b := by
  classical
  have he : D.erase b ⊆ D := Finset.erase_subset _ _
  have hdis : AddDissociated ((D.erase b : Finset ℤ) : Set ℤ) :=
    AddDissociated.subset (Finset.coe_subset.mpr he) basis.dissociated
  have hi : AddDissociated ((insert x (D.erase b) : Finset ℤ) : Set ℤ) := by
    by_contra h
    exact required (ternaryRep_of_dependent_insert hdis h)
  have hxE : x ∉ D.erase b := fun h ↦ hxD (he h)
  have hc : (insert x (D.erase b)).card = D.card := by
    rw [Finset.card_insert_of_notMem hxE, Finset.card_erase_add_one hb]
  have w := basis.max_sum _ (Finset.insert_subset hxA (he.trans basis.subset)) hi hc
  rw [Finset.sum_insert hxE] at w
  have old := Finset.sum_erase_add D id hb
  have hne : x ≠ b := fun eq ↦ hxD (eq ▸ hb)
  change x + (D.erase b).sum id ≤ D.sum id at w
  change (D.erase b).sum id + b = D.sum id at old
  omega

#print axioms exists_maximumSumBasis
#print axioms ternaryRep_of_dependent_insert
#print axioms dependent_insert_of_ternaryRep
#print axioms MaximumSumBasis.represents
#print axioms MaximumSumBasis.lt_of_required
end JSP801
