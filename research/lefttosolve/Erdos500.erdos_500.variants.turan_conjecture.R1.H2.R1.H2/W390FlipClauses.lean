import Mathlib

/-! Soundness of local clauses in a finite weighted edit search for a clean 3-graph.
Here α indexes triples. Each quartet is supplied as its finite set of faces. -/
namespace W390FlipClauses

variable {α : Type*} [DecidableEq α]

def weight (w : α → ℕ) (S : Finset α) : ℕ := ∑ t ∈ S, w t

def present (G X q : Finset α) : Finset α :=
  q.filter (fun t => (t ∈ G ∧ t ∉ X) ∨ (t ∉ G ∧ t ∈ X))

def legal (G X q : Finset α) : Prop :=
  (present G X q).card ≠ 1 ∧ (present G X q).card ≠ 4

def options (w : α → ℕ) (limit : ℕ) (P Z q : Finset α) : Finset α :=
  q.filter (fun t => t ∉ P ∧ t ∉ Z ∧ weight w P + w t < limit)

omit [DecidableEq α] in
private theorem weight_mono (w : α → ℕ) {S T : Finset α} (sub : S ⊆ T) :
    weight w S ≤ weight w T :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- If a completion X starts with the flips P and avoids the locked original
faces Z, it must change an affordable additional face of every currently illegal
quartet that is legal in X. -/
theorem illegal_forces_hit (w : α → ℕ) (limit : ℕ) (G P Z X q : Finset α)
    (extendsFlips : P ⊆ X) (locked : Disjoint Z X) (cheap : weight w X < limit)
    (bad : ¬ legal G P q) (good : legal G X q) :
    ∃ t ∈ options w limit P Z q, t ∈ X := by
  classical
  by_contra absent
  have agree (t : α) (hq : t ∈ q) : t ∈ X ↔ t ∈ P := by
    refine ⟨?_, fun h => extendsFlips h⟩
    intro hx
    by_contra hp
    have hz : t ∉ Z := fun h => (Finset.disjoint_left.mp locked) h hx
    have small := (weight_mono w (Finset.insert_subset hx extendsFlips)).trans_lt cheap
    have amount : weight w (insert t P) = w t + weight w P := by
      simp only [weight, Finset.sum_insert hp]
    have affordable : weight w P + w t < limit := by omega
    exact absent ⟨t, Finset.mem_filter.mpr ⟨hq, hp, hz, affordable⟩, hx⟩
  have same : present G X q = present G P q := by
    ext t
    by_cases ht : t ∈ q
    · simp only [present, Finset.mem_filter, agree t ht]
    · simp [present, ht]
  apply bad
  unfold legal at good ⊢
  rwa [same] at good

omit [DecidableEq α] in
private theorem first_hit (X : Finset α) (xs : List α) (hit : ∃ t ∈ xs, t ∈ X) :
    ∃ l t r, xs = l ++ t :: r ∧ t ∈ X ∧ ∀ u ∈ l, u ∉ X := by
  classical
  induction xs with
  | nil =>
    obtain ⟨t, ht, _⟩ := hit
    cases ht
  | cons a xs ih =>
    by_cases ha : a ∈ X
    · exact ⟨[], a, xs, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hxX⟩ := hit
      have htail : x ∈ xs := (List.mem_cons.mp hx).resolve_left (fun he => ha (he ▸ hxX))
      obtain ⟨l, t, r, heq, ht, hl⟩ := ih ⟨x, htail, hxX⟩
      refine ⟨a :: l, t, r, congrArg (List.cons a) heq, ht, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      · exact hl _ hu

/-- Splitting on the first changed option allows each later branch to keep
all of its earlier siblings locked at their original values. -/
theorem ordered_children_cover (P Z X : Finset α) (xs : List α)
    (extendsFlips : P ⊆ X) (locked : Disjoint Z X) (hit : ∃ t ∈ xs, t ∈ X) :
    ∃ l t r, xs = l ++ t :: r ∧ insert t P ⊆ X ∧ Disjoint (Z ∪ l.toFinset) X := by
  obtain ⟨l, t, r, split, ht, hl⟩ := first_hit X xs hit
  refine ⟨l, t, r, split, Finset.insert_subset ht extendsFlips, Finset.disjoint_left.mpr ?_⟩
  intro u hu hx
  rcases Finset.mem_union.mp hu with hz | hl'
  · exact Finset.disjoint_left.mp locked hz hx
  · exact hl u (List.mem_toFinset.mp hl') hx

/-- Each disjoint clause needs a different new face. Any certified lower cost
for the faces in each clause can therefore be added to the existing cost. -/
theorem disjoint_clause_bound {ι : Type*} [Fintype ι] (w : α → ℕ) (P X : Finset α)
    (clauses : ι → Finset α) (lower : ι → ℕ) (extendsFlips : P ⊆ X)
    (apart : ∀ i j, i ≠ j → Disjoint (clauses i) (clauses j))
    (floor : ∀ i, ∀ t ∈ clauses i, lower i ≤ w t)
    (hit : ∀ i, ∃ t ∈ clauses i, t ∈ X ∧ t ∉ P) :
    weight w P + (∑ i, lower i) ≤ weight w X := by
  classical
  let f (i : ι) := Classical.choose (hit i)
  have chosen (i : ι) : f i ∈ clauses i ∧ f i ∈ X ∧ f i ∉ P := Classical.choose_spec (hit i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have hj : f i ∈ clauses j := by rw [eq]; exact (chosen j).1
    exact (Finset.disjoint_left.mp (apart i j ne)) (chosen i).1 hj
  let T := Finset.univ.image f
  have dis : Disjoint P T := by
    apply Finset.disjoint_left.mpr
    intro t hp ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (chosen i).2.2 hp
  have sub : P ∪ T ⊆ X := by
    intro t ht
    rcases Finset.mem_union.mp ht with hp | hT
    · exact extendsFlips hp
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
      exact (chosen i).2.1
  have total : weight w T = ∑ i, w (f i) := by
    unfold weight
    exact Finset.sum_image inj.injOn
  calc
    weight w P + (∑ i, lower i) ≤ weight w P + ∑ i, w (f i) :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => floor i (f i) (chosen i).1)) _
    _ = weight w (P ∪ T) := by
      rw [← total]
      exact (Finset.sum_union dis).symm
    _ ≤ weight w X := weight_mono w sub

/-- All clean completions of this partial edit have cost at least the threshold. -/
def Certified (w : α → ℕ) (limit : ℕ) (G : Finset α) (Q : Finset (Finset α))
    (P Z : Finset α) : Prop :=
  ∀ X : Finset α, P ⊆ X → Disjoint Z X → (∀ q ∈ Q, legal G X q) → limit ≤ weight w X

/-- A branching certificate selects one illegal quartet and proves every child
safe. A vacant option list is the case of a clause with no affordable face. -/
theorem branch_certificate (w : α → ℕ) (limit : ℕ) (G : Finset α) (Q : Finset (Finset α))
    (P Z q : Finset α) (hq : q ∈ Q) (bad : ¬ legal G P q) (xs : List α)
    (complete : ∀ t ∈ options w limit P Z q, t ∈ xs)
    (children : ∀ (l : List α) (t : α) (r : List α), xs = l ++ t :: r →
      Certified w limit G Q (insert t P) (Z ∪ l.toFinset)) :
    Certified w limit G Q P Z := by
  intro X extendsFlips locked clean
  by_contra! cheap
  obtain ⟨t, ht, hx⟩ := illegal_forces_hit w limit G P Z X q extendsFlips locked cheap bad (clean q hq)
  obtain ⟨l, u, r, split, extendsFlips', locked'⟩ :=
    ordered_children_cover P Z X xs extendsFlips locked ⟨t, complete t ht, hx⟩
  exact (not_le_of_gt cheap) (children l u r split X extendsFlips' locked' clean)

/-- A finite family of pairwise disjoint option sets can close a leaf directly
when the sum of their lower costs exhausts the remaining budget. -/
theorem budget_certificate {ι : Type*} [Fintype ι] (w : α → ℕ) (limit : ℕ)
    (G : Finset α) (Q : Finset (Finset α)) (P Z : Finset α) (q : ι → Finset α)
    (member : ∀ i, q i ∈ Q) (bad : ∀ i, ¬ legal G P (q i))
    (apart : ∀ i j, i ≠ j →
      Disjoint (options w limit P Z (q i)) (options w limit P Z (q j)))
    (lower : ι → ℕ) (floor : ∀ i, ∀ t ∈ options w limit P Z (q i), lower i ≤ w t)
    (enough : limit ≤ weight w P + ∑ i, lower i) : Certified w limit G Q P Z := by
  intro X extendsFlips locked clean
  by_contra! cheap
  have hit (i : ι) : ∃ t ∈ options w limit P Z (q i), t ∈ X ∧ t ∉ P := by
    obtain ⟨t, ht, hx⟩ :=
      illegal_forces_hit w limit G P Z X (q i) extendsFlips locked cheap (bad i) (clean _ (member i))
    exact ⟨t, ht, hx, (Finset.mem_filter.mp ht).2.1⟩
  exact (not_le_of_gt cheap) (enough.trans
    (disjoint_clause_bound w P X (fun i => options w limit P Z (q i)) lower extendsFlips apart floor hit))

end W390FlipClauses
