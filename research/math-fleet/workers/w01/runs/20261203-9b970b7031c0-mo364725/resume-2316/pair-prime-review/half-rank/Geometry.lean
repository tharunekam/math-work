import Pivots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace W01MO364725.PairPrime.HalfRank
open Submodule Module
open scoped BigOperators Classical

abbrev Face (m : ℕ) := Finset (Fin m)

def extensions {m : ℕ} (r : Face m) (S : Finset (Face m)) : Finset (Fin m) :=
  Finset.univ.filter (fun a => a ∉ r ∧ insert a r ∈ S)

def col {m : ℕ} (K : Type*) [Field K] (R : Finset (Face m)) (t : Face m) (r : ↥R) : K :=
  incidence K r.val t

noncomputable def colRank {m : ℕ} (K : Type*) [Field K] (R S : Finset (Face m)) : ℕ :=
  finrank K (span K (col K R '' (S : Set (Face m))))

theorem extensions_disjoint {m : ℕ} (r : Face m) (S : Finset (Face m)) :
    Disjoint r (extensions r S) := by
  apply Finset.disjoint_left.mpr
  intro a ha he
  exact (Finset.mem_filter.mp he).2.1 ha

theorem colRank_mono {m : ℕ} (K : Type*) [Field K] (R : Finset (Face m)) {S T : Finset (Face m)}
    (h : S ⊆ T) : colRank K R S ≤ colRank K R T :=
  Submodule.finrank_mono (span_mono (Set.image_mono h))

/-- One fresh coefficient row forces strictly larger field rank after the removed block is restored. -/
theorem peel_rank {m : ℕ} (K : Type*) [Field K] (R : Finset (Face m)) {S T : Finset (Face m)}
    (hST : S ⊆ T) (r : ↥R) (a : Face m) (ha : a ∈ T) (hdiag : col K R a r ≠ 0)
    (hz : ∀ b ∈ S, col K R b r = 0) : colRank K R S < colRank K R T := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge (span_mono (Set.image_mono hST))
  intro hbad
  have hhold : span K (col K R '' (S : Set (Face m))) ≤
      LinearMap.ker (LinearMap.proj r : (↥R → K) →ₗ[K] K) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hz j hj
  exact hdiag (hhold (hbad (subset_span ⟨a,ha,rfl⟩)))

theorem indep_count_le_rank {m : ℕ} (K : Type*) [Field K] (R S : Finset (Face m))
    {I : Type*} [Fintype I] (pick : I → Face m) (hs : ∀ i, pick i ∈ S)
    (ind : LinearIndependent K (col K R ∘ pick)) : Fintype.card I ≤ colRank K R S := by
  rw [← finrank_span_eq_card ind]
  apply Submodule.finrank_mono
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨pick i,hs i,rfl⟩

/-- With a fixed vertex order, distinct hit ridges have a common triangular certificate over all fields. -/
theorem hit_independent {m : ℕ} (K : Type*) [Field K] (R : Finset (Face m))
    {I : Type*} [Fintype I] (o : Equiv.Perm (Fin m)) (row : I → ↥R) (v : I → Fin m)
    (inj : Function.Injective row) (outside : ∀ i, v i ∉ (row i).val)
    (early : ∀ i a, a ∈ (row i).val → o (v i) < o a) :
    LinearIndependent K (fun i => col K R (insert (v i) (row i).val)) := by
  classical
  let weight (r : Face m) := ∑ a ∈ r, (o a).val
  apply triangular_independent _ row (fun r => weight r.val)
  · intro i
    exact (incidence_nonzero K _ _).2 ⟨v i,outside i,rfl⟩
  · intro i j hij hn
    obtain ⟨x,hx,he⟩ := (incidence_nonzero K _ _).1 hn
    have hne : x ≠ v j := by
      intro hxv
      rw [hxv] at he hx
      have same := congrArg (fun a : Face m => a.erase (v j)) he
      simp [outside j,hx] at same
      exact hij (inj same.symm)
    have memx : x ∈ (row j).val := by
      have hh : x ∈ insert (v j) (row j).val := he ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hh).resolve_left hne
    have hw := congrArg weight he
    have hj := outside j
    simp only [weight,Finset.sum_insert hj,Finset.sum_insert hx] at hw
    have hearly : (o (v j)).val < (o x).val := early j x memx
    change (∑ a ∈ (row i).val, (o a).val) < ∑ a ∈ (row j).val, (o a).val
    omega

/-- Independent columns cannot outnumber the rows on which one of those columns is nonzero. -/
theorem active_card_bound {m : ℕ} (R S : Finset (Face m))
    (hi : LinearIndepOn ℚ (col ℚ R) (S : Set (Face m))) :
    S.card ≤ Fintype.card {r : ↥R // (extensions r.val S).Nonempty} := by
  classical
  let Pred (r : ↥R) := (extensions r.val S).Nonempty
  let ext : ({r : ↥R // Pred r} → ℚ) →ₗ[ℚ] (↥R → ℚ) :=
    { toFun := fun f r => if h : Pred r then f ⟨r,h⟩ else 0
      map_add' := by intro f g; funext r; by_cases h : Pred r <;> simp [h]
      map_smul' := by intro x f; funext r; by_cases h : Pred r <;> simp [h] }
  let w (s : ↥S) (r : {r : ↥R // Pred r}) := col ℚ R s.val r.val
  have heq : ext ∘ w = (fun s : ↥S => col ℚ R s.val) := by
    funext s r
    change (if h : Pred r then w s ⟨r,h⟩ else 0) = col ℚ R s.val r
    by_cases h : Pred r
    · simp [h,w]
    · simp only [h, dite_false]
      symm
      by_contra hn
      obtain ⟨u,hu,hs⟩ := (incidence_nonzero ℚ _ _).1 hn
      apply h
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hs ▸ s.property⟩⟩
  have hind : LinearIndependent ℚ w := LinearIndependent.of_comp ext (heq.symm ▸ hi)
  simpa [Pred] using hind.fintype_card_le_finrank

#print axioms hit_independent
#print axioms active_card_bound
end W01MO364725.PairPrime.HalfRank
