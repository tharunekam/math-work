module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section
namespace A154258.Matching

abbrev Edge := Nat × Nat
abbrev Vertex := Sum Nat Nat

def incident (v : Vertex) (e : Edge) : Prop :=
  v = Sum.inl e.1 ∨ v = Sum.inr e.2

instance (v : Vertex) (e : Edge) : Decidable (incident v e) := by
  unfold incident
  infer_instance

def endpoints (m : Finset Edge) : Finset Vertex :=
  (m.image (fun e => Sum.inl e.1)) ∪ (m.image (fun e => Sum.inr e.2))

def matching (m : Finset Edge) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

def degree (g : Finset Edge) (v : Vertex) : Nat :=
  (g.filter (incident v)).card

theorem endpoint_mem {m : Finset Edge} {e : Edge} (he : e ∈ m) :
    Sum.inl e.1 ∈ endpoints m ∧ Sum.inr e.2 ∈ endpoints m :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
   Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem exists_matching_cover (g : Finset Edge) :
    ∃ m ⊆ g, matching m ∧ ∀ e ∈ g, ∃ v ∈ endpoints m, incident v e := by
  classical
  let choices := g.powerset.filter matching
  have h0 : ∅ ∈ choices := by simp [choices,matching]
  obtain ⟨m,hm,maximal⟩ := choices.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨sub,good⟩ := Finset.mem_filter.mp hm
  refine ⟨m,Finset.mem_powerset.mp sub,good,?_⟩
  intro e he
  by_contra! uncovered
  have sep (f : Edge) (hf : f ∈ m) : e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
    constructor
    · intro h
      exact uncovered _ (endpoint_mem hf).1 (Or.inl (congrArg Sum.inl h.symm))
    · intro h
      exact uncovered _ (endpoint_mem hf).2 (Or.inr (congrArg Sum.inr h.symm))
  have absent : e ∉ m := fun h => (sep e h).1 rfl
  have increased : insert e m ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he
      (Finset.mem_powerset.mp sub)),?_⟩
    intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (ne rfl).elim
      · exact sep y hy
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨(sep x hx).1.symm,(sep x hx).2.symm⟩
      · exact good x hx y hy ne
  have hle := maximal _ increased
  rw [Finset.card_insert_of_notMem absent] at hle
  omega

/-- The edge count squared is at most twice a matching size times the sum of
squared degrees. Both index coordinates are distinct on the resulting edges. -/
theorem matching_second_moment (g : Finset Edge) :
    ∃ m ⊆ g, matching m ∧ g.card^2 ≤ 2*m.card *
      ∑ v ∈ endpoints g, degree g v ^ 2 := by
  classical
  obtain ⟨m,sm,hmat,cover⟩ := exists_matching_cover g
  refine ⟨m,sm,hmat,?_⟩
  have hits : g ⊆ (endpoints m).biUnion (fun v => g.filter (incident v)) := by
    intro e he
    obtain ⟨v,hv,hi⟩ := cover e he
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨he,hi⟩⟩
  have bound : g.card ≤ ∑ v ∈ endpoints m, degree g v :=
    (Finset.card_le_card hits).trans Finset.card_biUnion_le
  have cs : (∑ v ∈ endpoints m, degree g v)^2 ≤ (endpoints m).card *
      ∑ v ∈ endpoints m, degree g v^2 := by
    exact_mod_cast (sq_sum_le_card_mul_sum_sq (s := endpoints m) (f := fun v => (degree g v : ℤ)))
  have ec : (endpoints m).card ≤ 2*m.card := by
    exact (Finset.card_union_le _ _).trans (by
      simpa only [two_mul] using Nat.add_le_add (Finset.card_image_le (s := m)
        (f := fun e => (Sum.inl e.1 : Vertex))) (Finset.card_image_le
        (s := m) (f := fun e => (Sum.inr e.2 : Vertex))))
  have verts : endpoints m ⊆ endpoints g :=
    Finset.union_subset_union (Finset.image_subset_image sm) (Finset.image_subset_image sm)
  exact (Nat.pow_le_pow_left bound 2).trans (cs.trans (Nat.mul_le_mul ec
    (Finset.sum_le_sum_of_subset_of_nonneg verts (fun _ _ _ => Nat.zero_le _))))

end A154258.Matching

#print axioms A154258.Matching.exists_matching_cover
#print axioms A154258.Matching.matching_second_moment
