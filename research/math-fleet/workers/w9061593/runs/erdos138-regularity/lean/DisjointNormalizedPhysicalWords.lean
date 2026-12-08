import NormalizedActualPhysicalWords

namespace E138Regularity.Straightening
open Finset

private theorem signed_zip_maps {α β : Type*} (xs : List α) (ys : List β)
    (len : xs.length=ys.length) : (xs.zip ys).map Prod.fst=xs ∧ (xs.zip ys).map Prod.snd=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have same : xs.length=ys.length := Nat.succ.inj len
      obtain ⟨hx,hy⟩ := ih ys same
      simpa [List.zip,hx,hy]

/-- Requiring the declared length guards the truncating list zip. -/
def NormalizedPhysicalWord (levels : List PositivePhysicalLevel) (x low high : ℤ) (ns : List ℤ) : Prop :=
  levels.length=ns.length ∧ normalizedLiftedValue (levels.zip ns) x low high

theorem normalized_physical_word_exact (levels : List PositivePhysicalLevel) (x low high : ℤ) (ns : List ℤ) :
    NormalizedPhysicalWord levels x low high ns ↔
      ActualPhysicalLiftPath levels x ns ∧ PhysicalLevelsSupported levels x ∧
      low≤originalFinalValue levels x ∧ originalFinalValue levels x≤high := by
  constructor
  · rintro ⟨len,cell⟩
    obtain ⟨first,second⟩ := signed_zip_maps levels ns len
    simpa only [first,second] using (normalized_word_iff_honest _ _ _ _).mp cell
  · rintro ⟨actual,supported,lo,hi⟩
    have len := (actual_physical_lift_digits actual).1.symm
    obtain ⟨first,second⟩ := signed_zip_maps levels ns len
    refine ⟨len,(normalized_word_iff_honest _ _ _ _).mpr ?_⟩
    simpa only [first,second] using And.intro actual (And.intro supported (And.intro lo hi))

/-- Existence, uniqueness, and the exact two-sided converse hold for the
full finite candidate universe. Every supported original point is counted
once and every counted point satisfies the true nested cyclic tests. -/
theorem unique_normalized_candidate_iff (levels : List PositivePhysicalLevel) (x low high : ℤ) :
    (∃! ns, ns∈physicalLiftCandidates levels.length ∧ NormalizedPhysicalWord levels x low high ns) ↔
      PhysicalLevelsSupported levels x ∧ low≤originalFinalValue levels x ∧ originalFinalValue levels x≤high := by
  constructor
  · rintro ⟨ns,⟨_,cell⟩,_⟩
    exact ((normalized_physical_word_exact _ _ _ _ _).mp cell).2
  · rintro ⟨supp,lo,hi⟩
    obtain ⟨ns,path,unique⟩ := unique_actual_lifts_all_orders levels x supp
    refine ⟨ns,⟨all_actual_lifts_in_candidates path,
      (normalized_physical_word_exact _ _ _ _ _).mpr ⟨path,supp,lo,hi⟩⟩,?_⟩
    intro other info
    exact unique other ((normalized_physical_word_exact _ _ _ _ _).mp info.2).1

end E138Regularity.Straightening
