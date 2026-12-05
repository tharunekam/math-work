import Mathlib.Data.Finset.Card

namespace Erdos165.Residual

variable {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

def Independent (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ E x y

/-- Vertices that can still extend the independent set S. -/
def outside (vertices S : Finset V) : Finset V :=
  vertices.filter (fun x => x ∉ S ∧ ∀ y ∈ S, ¬ E y x)

def neighbors (vertices : Finset V) (v : V) : Finset V :=
  vertices.filter (E v)

/-- If every B vertices contain t independent vertices, then every independent
prefix S in a graph with independence number less than |S|+t leaves fewer
than B possible extension vertices. -/
theorem outside_lt (symm : ∀ x y, E x y → E y x)
    {vertices S : Finset V} (sub : S ⊆ vertices) (indep : Independent E S)
    {B t : ℕ} (forbidden : ∀ I ⊆ vertices, Independent E I → I.card < S.card + t)
    (threshold : ∀ T ⊆ vertices, B ≤ T.card →
      ∃ I ⊆ T, Independent E I ∧ t ≤ I.card) :
    (outside E vertices S).card < B := by
  by_contra! h
  let R := outside E vertices S
  obtain ⟨I, hIR, hI, hi⟩ := threshold R (Finset.filter_subset _ _) h
  have facts {x : V} (hx : x ∈ I) : x ∈ vertices ∧ x ∉ S ∧ ∀ y ∈ S, ¬ E y x :=
    Finset.mem_filter.mp (hIR hx)
  have dis : Disjoint S I :=
    Finset.disjoint_left.mpr (fun _ hs hi => (facts hi).2.1 hs)
  have combined : Independent E (S ∪ I) := by
    intro x hx y hy ne
    rcases Finset.mem_union.mp hx with xs | xi <;> rcases Finset.mem_union.mp hy with ys | yi
    · exact indep _ xs _ ys ne
    · exact (facts yi).2.2 x xs
    · exact fun edge => (facts xi).2.2 y ys (symm x y edge)
    · exact hI _ xi _ yi ne
  have ub := forbidden (S ∪ I) (Finset.union_subset sub (fun _ hi => (facts hi).1)) combined
  rw [Finset.card_union_of_disjoint dis] at ub
  omega

/-- The intersection of the two open neighborhoods is charged only once. -/
theorem pair_codegree_budget (vertices : Finset V) (u v : V) {B : ℕ}
    (res : (outside E vertices {u,v}).card < B) :
    vertices.card + ((neighbors E vertices u) ∩ (neighbors E vertices v)).card <
      B + 2 + (neighbors E vertices u).card + (neighbors E vertices v).card := by
  let A := neighbors E vertices u
  let C := neighbors E vertices v
  let R := outside E vertices {u,v}
  have cover : vertices ⊆ R ∪ ({u,v} ∪ (A ∪ C)) := by
    intro x hx
    by_cases pair : x ∈ ({u,v} : Finset V)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ pair)
    by_cases a : E u x
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,a⟩)))
    by_cases c : E v x
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,c⟩)))
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨hx,pair,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact a
    · have e : y = v := Finset.mem_singleton.mp h
      simpa [e] using c
  have cd := Finset.card_le_card cover
  have s1 := Finset.card_union_le R (({u,v} : Finset V) ∪ (A ∪ C))
  have s2 := Finset.card_union_le ({u,v} : Finset V) (A ∪ C)
  have s3 := Finset.card_union_add_card_inter A C
  have two : ({u,v} : Finset V).card ≤ 2 := Finset.card_le_two
  change R.card < B at res
  change vertices.card + (A ∩ C).card < B + 2 + A.card + C.card
  omega

/-- In a graph without an independent (t+2)-set, this bounds the codegree
of every nonedge from any valid t-independent-set threshold B. -/
theorem pair_budget_of_threshold (symm : ∀ x y, E x y → E y x)
    {vertices : Finset V} {u v : V} (hu : u ∈ vertices) (hv : v ∈ vertices)
    (ne : u ≠ v) (nonedge : ¬ E u v) {B t : ℕ}
    (forbidden : ∀ I ⊆ vertices, Independent E I → I.card < t + 2)
    (threshold : ∀ T ⊆ vertices, B ≤ T.card →
      ∃ I ⊆ T, Independent E I ∧ t ≤ I.card) :
    vertices.card + ((neighbors E vertices u) ∩ (neighbors E vertices v)).card <
      B + 2 + (neighbors E vertices u).card + (neighbors E vertices v).card := by
  have sub : ({u,v} : Finset V) ⊆ vertices := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hu
    · simpa [Finset.mem_singleton.mp h] using hv
  have ic : Independent E ({u,v} : Finset V) := by
    intro x hx y hy xy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (xy rfl).elim | exact nonedge | exact fun h => nonedge (symm _ _ h)
  have card : ({u,v} : Finset V).card = 2 := by simp [ne]
  apply pair_codegree_budget E vertices u v
  apply outside_lt E symm sub ic _ threshold
  intro I hi hI
  simpa [card, Nat.add_comm] using forbidden I hi hI

end Erdos165.Residual

#print axioms Erdos165.Residual.outside_lt
#print axioms Erdos165.Residual.pair_codegree_budget
#print axioms Erdos165.Residual.pair_budget_of_threshold
