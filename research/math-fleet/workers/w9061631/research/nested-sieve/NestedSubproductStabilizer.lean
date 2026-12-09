module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Group.Basic

/-! In a finite list of factors of a commutative monoid, count the factors
which fail to preserve the final set of attainable subproducts. The result
also applies after quotienting a finite abelian group by the stabilizer. -/

public section

namespace SierpinskiSubproducts

variable {G : Type*} [CommMonoid G]

def Preserves (g : G) (s : Finset G) : Prop :=
  ∀ x ∈ s, g*x ∈ s

noncomputable def extend (g : G) (s : Finset G) : Finset G := by
  classical
  exact s ∪ s.image (fun x => g*x)

noncomputable def attainable (s : Finset G) : List G → Finset G
  | [] => s
  | g::gs => attainable (extend g s) gs

private theorem subset_extend (g : G) (s : Finset G) : s ⊆ extend g s := by
  classical
  intro x hx
  exact Finset.mem_union_left _ hx

private theorem preserves_extend {g h : G} {s : Finset G}
    (keep : Preserves g s) : Preserves g (extend h s) := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with old|extra
  · exact Finset.mem_union_left _ (keep x old)
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp extra
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨g*y,keep y hy,by ac_rfl⟩

private theorem preserves_attainable {g : G} {s : Finset G} (keep : Preserves g s)
    (xs : List G) : Preserves g (attainable s xs) := by
  induction xs generalizing s with
  | nil => exact keep
  | cons h hs ih => exact ih (preserves_extend keep)

private theorem grows_if_lost {g : G} {s : Finset G} (lost : ¬ Preserves g s) :
    s.card < (extend g s).card := by
  classical
  apply Finset.card_lt_card
  refine lt_of_le_of_ne (subset_extend g s) ?_
  intro eqn
  apply lost
  intro x hx
  have mem : g*x ∈ extend g s :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  simpa only [← eqn] using mem

noncomputable def outsideCount (s : Finset G) (xs : List G) : ℕ := by
  classical
  exact xs.countP (fun g => decide (¬ Preserves g s))

/-- The initial cardinality plus the number of factors which fail to
preserve the final set is bounded by the final cardinality. -/
theorem outsideCount_le_growth (s : Finset G) (xs : List G) :
    outsideCount (attainable s xs) xs + s.card ≤ (attainable s xs).card := by
  classical
  induction xs generalizing s with
  | nil => simp [outsideCount,attainable]
  | cons g gs ih =>
    let t := extend g s
    let finalSet := attainable t gs
    have inductionBound : outsideCount finalSet gs + t.card ≤ finalSet.card := ih t
    change outsideCount finalSet (g::gs) + s.card ≤ finalSet.card
    by_cases keep : Preserves g finalSet
    · have step : outsideCount finalSet (g::gs) = outsideCount finalSet gs := by
        simp [outsideCount,keep]
      have inc : s.card ≤ t.card := Finset.card_le_card (subset_extend g s)
      omega
    · have lost : ¬ Preserves g s := by
        intro old
        exact keep (preserves_attainable (preserves_extend old) gs)
      have step : outsideCount finalSet (g::gs) = outsideCount finalSet gs+1 := by
        simp [outsideCount,keep]
      have inc : s.card < t.card := grows_if_lost lost
      omega

/-- Start with the identity, as for the divisors of an integer described by
its prime factors with multiplicity. -/
theorem outsideCount_subproducts (xs : List G) :
    outsideCount (attainable {1} xs) xs + 1 ≤ (attainable {1} xs).card := by
  simpa only [Finset.card_singleton] using outsideCount_le_growth ({1} : Finset G) xs

end SierpinskiSubproducts
