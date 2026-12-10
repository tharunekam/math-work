import ClassifierHallGeometry

/-!
# Finite domains for the four distant vertices

This file imports the checked partial-Hall geometry. It treats a collision
filter as a separate, explicit obligation. The correctness of an external
search program is never assumed.
-/

namespace Cage70.PartialHall

open Finset Erdos64Cage35
open private linked_symm' linked_card' rowNear_of_linked from ClassifierHallGeometry

/-- Compute the exact size by covering the ball by the root, its six
neighbors, and at most four further vertices per neighbor. -/
theorem fourBall_card_eq {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) (x : Fin n) : (fourBall R x).card = 31 := by
  let K := univ.filter (fun y => linked R x y)
  have kc : K.card = 6 := linked_card' h x
  have cover : fourBall R x ⊆ insert x K ∪ K.biUnion (second R x) := by
    intro z hz
    by_cases hx : z = x
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inl hx)))
    by_cases hk : linked R x z
    · exact mem_union.mpr (Or.inl (mem_insert.mpr
        (Or.inr (mem_filter.mpr ⟨mem_univ _, hk⟩))))
    rcases (mem_filter.mp hz).2 with he | hl | ⟨y, hxy, hyz⟩
    · exact (hx he).elim
    · exact (hk hl).elim
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨y, mem_filter.mpr ⟨mem_univ _, hxy⟩,
          mem_filter.mpr ⟨mem_univ _, hyz, hx, hk⟩⟩))
  have total : (K.biUnion (second R x)).card ≤ 24 := by
    calc
      _ ≤ ∑ y ∈ K, (second R x y).card := Finset.card_biUnion_le
      _ = ∑ _y ∈ K, 4 := by
        apply Finset.sum_congr rfl
        intro y hy
        exact second_card h (mem_filter.mp hy).2
      _ = 24 := by rw [Finset.sum_const, smul_eq_mul, kc]
  have first := Finset.card_insert_le x K
  have top := (card_le_card cover).trans (Finset.card_union_le _ _)
  have bottom := fourBall_card (U := R) h (fun _ _ he => he) x
  omega

abbrev Vertex35 := Fin 35
abbrev Matrix35 := Vertex35 → Vertex35 → Bool

def outside (R : Matrix35) (x : Vertex35) : Finset Vertex35 :=
  (fourBall R x)ᶜ

theorem outside_card {R : Matrix35} (h : ValidInc 35 R) (x : Vertex35) :
    (outside R x).card = 4 := by
  rw [outside, Finset.card_compl, Fintype.card_fin, fourBall_card_eq h]

private theorem ball_swap {R : Matrix35} {x z : Vertex35}
    (hz : z ∈ fourBall R x) : x ∈ fourBall R z := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hz).2 with he | hl | ⟨y, hxy, hyz⟩
  · exact Or.inl he.symm
  · exact Or.inr (Or.inl (linked_symm' hl))
  · exact Or.inr (Or.inr ⟨y, linked_symm' hyz, linked_symm' hxy⟩)

theorem outside_swap (R : Matrix35) (x z : Vertex35) :
    z ∈ outside R x ↔ x ∈ outside R z := by
  simp only [outside, mem_compl]
  exact not_congr ⟨ball_swap, ball_swap⟩

/-- Adding incidences can only remove candidates for the distant set. -/
theorem outside_antitone {P R : Matrix35}
    (sub : ∀ p l, P p l = true → R p l = true) (x : Vertex35) :
    outside R x ⊆ outside P x := by
  have lift : ∀ {p q}, linked P p q → linked R p q := by
    rintro p q ⟨hne, l, hp, hq⟩
    exact ⟨hne, l, sub p l hp, sub q l hq⟩
  intro z hz
  apply mem_compl.mpr
  intro hp
  apply (mem_compl.mp hz)
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hp).2 with he | hl | ⟨y, hxy, hyz⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl (lift hl))
  · exact Or.inr (Or.inr ⟨y, lift hxy, lift hyz⟩)

/-- Every vertex outside even the bitwise upper ball is necessarily distant. -/
theorem mandatory_subset {R : Matrix35} {rows : Vertex35 → ℕ}
    (contains : ∀ p l, R p l = true → (rows p).testBit l.val = true) (x : Vertex35) :
    (rowFourBall rows x)ᶜ ⊆ outside R x := by
  intro z hz
  apply mem_compl.mpr
  intro actual
  apply (mem_compl.mp hz)
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp actual).2 with he | hl | ⟨y, hxy, hyz⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl (rowNear_of_linked contains hl))
  · exact Or.inr (Or.inr ⟨y, rowNear_of_linked contains hxy,
      rowNear_of_linked contains hyz⟩)

abbrev Domains := Vertex35 → Finset (Finset Vertex35)

/-- Each row is a family of allowed four-element distant sets. -/
def candidates (P : Matrix35) (rows : Vertex35 → ℕ)
    (allowed : Vertex35 → Finset Vertex35 → Bool) : Domains :=
  fun x => ((outside P x).powersetCard 4).filter fun S =>
    (rowFourBall rows x)ᶜ ⊆ S ∧ allowed x S = true

theorem outside_mem_candidates {P R : Matrix35} {rows : Vertex35 → ℕ}
    {allowed : Vertex35 → Finset Vertex35 → Bool}
    (h : ValidInc 35 R) (sub : ∀ p l, P p l = true → R p l = true)
    (contains : ∀ p l, R p l = true → (rows p).testBit l.val = true)
    (accept : ∀ x, allowed x (outside R x) = true) (x : Vertex35) :
    outside R x ∈ candidates P rows allowed x :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨outside_antitone sub x, outside_card h x⟩,
    mandatory_subset contains x, accept x⟩

/-- Delete a proposed row if another row cannot agree with it on membership
of their common unordered pair. -/
def trim (F : Domains) : Domains :=
  fun x => (F x).filter fun S =>
    ∀ y : Vertex35, ∃ T ∈ F y, (y ∈ S ↔ x ∈ T)

def propagate : ℕ → Domains → Domains
  | 0, F => F
  | k + 1, F => trim (propagate k F)

theorem propagate_preserves {R : Matrix35} {F : Domains}
    (valid : ∀ x, outside R x ∈ F x) (k : ℕ) :
    ∀ x, outside R x ∈ propagate k F x := by
  induction k with
  | zero => exact valid
  | succ k ih =>
    intro x
    exact mem_filter.mpr ⟨ih x, fun y => ⟨outside R y, ih y, outside_swap R x y⟩⟩

/-- A finite empty-domain witness rules out a valid completion satisfying the
explicit local filter. No claim is made about arbitrary external filters. -/
theorem empty_domain_impossible {P R : Matrix35} {rows : Vertex35 → ℕ}
    {allowed : Vertex35 → Finset Vertex35 → Bool}
    (h : ValidInc 35 R) (sub : ∀ p l, P p l = true → R p l = true)
    (contains : ∀ p l, R p l = true → (rows p).testBit l.val = true)
    (accept : ∀ x, allowed x (outside R x) = true)
    (k : ℕ) (x : Vertex35)
    (empty : propagate k (candidates P rows allowed) x = ∅) : False := by
  have mem := propagate_preserves (outside_mem_candidates h sub contains accept) k x
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

end Cage70.PartialHall

#print axioms Cage70.PartialHall.fourBall_card_eq
#print axioms Cage70.PartialHall.outside_mem_candidates
#print axioms Cage70.PartialHall.propagate_preserves
#print axioms Cage70.PartialHall.empty_domain_impossible
