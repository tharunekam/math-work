import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
A spoke at vertex x has its own colour d x. An existing rim edge x y forbids
the pair (c x y, c x y). Finite choices at each vertex suffice for compactness,
even when their sizes have no common bound.
-/
namespace Erdos595Research

open Filter

universe u
variable {V : Type u}

/-- Once each vertex has a finite list of colours, global feasibility equals
feasibility on every finite set. The lists may have different types; the two
arguments of the constraint can therefore have different types as well. -/
theorem finite_list_compactness (L : V → Type*) [∀ x, Finite (L x)]
    (test : (x y : V) → L x → L y → Prop) :
    (∃ d : (x : V) → L x, ∀ x y, test x y (d x) (d y)) ↔
      ∀ s : Finset V, ∃ d : (x : V) → L x,
        ∀ x ∈ s, ∀ y ∈ s, test x y (d x) (d y) := by
  classical
  constructor
  · rintro ⟨d, hd⟩ s
    exact ⟨d, fun x _ y _ => hd x y⟩
  · intro h
    choose d hd using h
    let U := Ultrafilter.of (atTop : Filter (Finset V))
    have hit (x : V) : ∀ᶠ s : Finset V in U, x ∈ s :=
      Ultrafilter.of_le _ (Filter.eventually_finset_mem_atTop x)
    have stabilizes (x : V) : ∃ a : L x, ∀ᶠ s : Finset V in U, d s x = a := by
      apply (Ultrafilter.eventually_exists_iff (f := U)).mp
      exact Filter.Eventually.of_forall fun s => ⟨d s x, rfl⟩
    choose a ha using stabilizes
    refine ⟨a, fun x y => ?_⟩
    obtain ⟨s, hx, hy, ex, ey⟩ :=
      ((hit x).and ((hit y).and ((ha x).and (ha y)))).exists
    simpa only [← ex, ← ey] using hd s x hx y hy

/-- Failure with unrestricted natural-number colours is equivalent to a finite
obstruction for *every vertex-dependent upper bound*. -/
theorem no_spokes_iff_finite_obstructions (rel : V → V → Prop) (c : V → V → ℕ) :
    (¬ ∃ d : V → ℕ, ∀ x y, rel x y → ¬ (d x = c x y ∧ d y = c x y)) ↔
      ∀ b : V → ℕ, ∃ s : Finset V, ¬ ∃ d : (x : V) → Fin (b x + 1),
        ∀ x ∈ s, ∀ y ∈ s, rel x y → ¬ ((d x).val = c x y ∧ (d y).val = c x y) := by
  classical
  constructor
  · intro no b
    by_contra h
    obtain ⟨d, hd⟩ := (finite_list_compactness (fun x => Fin (b x + 1))
      (fun x y a e => rel x y → ¬ (a.val = c x y ∧ e.val = c x y))).mpr
        (by
          intro s
          by_contra fail
          exact h ⟨s, fail⟩)
    exact no ⟨fun x => (d x).val, hd⟩
  · rintro obstruction ⟨d, hd⟩
    obtain ⟨s, fail⟩ := obstruction d
    exact fail ⟨fun x => ⟨d x, Nat.lt_succ_self _⟩, fun x _ y _ => hd x y⟩

/-- The unrestricted rim condition in the registered independent-apex reduction,
stated directly for an induced vertex set of a simple graph. -/
theorem rim_obstruction_iff (G : SimpleGraph V) (R : Set V) (c : V → V → ℕ) :
    (¬ ∃ d : V → ℕ, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ¬ (d x = c x y ∧ d y = c x y)) ↔
      ∀ b : V → ℕ, ∃ s : Finset V, ¬ ∃ d : (x : V) → Fin (b x + 1),
        ∀ x ∈ s, ∀ y ∈ s, (x ∈ R ∧ y ∈ R ∧ G.Adj x y) →
          ¬ ((d x).val = c x y ∧ (d y).val = c x y) := by
  rw [← no_spokes_iff_finite_obstructions (fun x y => x ∈ R ∧ y ∈ R ∧ G.Adj x y) c]
  apply not_congr
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun x y h => hd x h.1 y h.2.1 h.2.2⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, fun x hx y hy hxy => hd x y ⟨hx, hy, hxy⟩⟩

end Erdos595Research

#print axioms Erdos595Research.finite_list_compactness
#print axioms Erdos595Research.no_spokes_iff_finite_obstructions
#print axioms Erdos595Research.rim_obstruction_iff
