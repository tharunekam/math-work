import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Group.Even

namespace W868.TriangleCycle

open Filter

variable {F E K : Type*}

def Split (face : F → Finset E) (b : E → K) (t : F) : Prop :=
  ∃ x ∈ face t, ∃ y ∈ face t, b x ≠ b y

def Mono (face : F → Finset E) (c : E → K) (k : K) (t : F) : Prop :=
  ∀ x ∈ face t, c x = k

/-- Finitely satisfiable pointwise requirements on finite faces glue to one
global two-colouring. No finiteness assumption on F or E is needed. -/
theorem compact_two (face : F → Finset E) (P : F → Prop)
    (finiteOK : ∀ s : Finset F, ∃ b : E → Fin 2,
      ∀ t ∈ s, P t → Split face b t) :
    ∃ b : E → Fin 2, ∀ t, P t → Split face b t := by
  classical
  choose d hd using finiteOK
  let U := Ultrafilter.of (atTop : Filter (Finset F))
  have hit (t : F) : ∀ᶠ s : Finset F in U, t ∈ s :=
    Ultrafilter.of_le _ (Filter.eventually_finset_mem_atTop t)
  have stabilizes (x : E) : ∃ a : Fin 2, ∀ᶠ s : Finset F in U, d s x = a := by
    apply (Ultrafilter.eventually_exists_iff (f := U)).mp
    exact Filter.Eventually.of_forall fun s => ⟨d s x, rfl⟩
  choose a ha using stabilizes
  have synchronizes (u : Finset E) :
      ∀ᶠ s : Finset F in U, ∀ x ∈ u, d s x = a x := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u _ ih =>
      apply ((ha x).and ih).mono
      intro s both y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact both.1
      · exact both.2 y hy
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨s, mem, eq⟩ := ((hit t).and (synchronizes (face t))).exists
  obtain ⟨x, hx, y, hy, hxy⟩ := hd s t mem ht
  exact ⟨x, hx, y, hy, fun h => hxy ((eq x hx).trans (h.trans (eq y hy).symm))⟩

/-- The abstract finite-colour premise for a finite family with no circuit.
Instantiating it by a finite graph theorem leaves no compactness premise. -/
def FiniteCircuitSplitting (face : F → Finset E) (circuit : Finset F → Prop) : Prop :=
  ∀ s : Finset F, (∀ u ⊆ s, ¬ circuit u) →
    ∃ b : E → Fin 2, ∀ t ∈ s, Split face b t

/-- If circuits cannot be monochromatic in some given countable colouring,
a two-colour refinement of each original colour eliminates all mono faces. -/
theorem recolour_iff (face : F → Finset E) (circuit : Finset F → Prop)
    (nonempty : ∀ s, circuit s → s.Nonempty)
    (finiteOK : FiniteCircuitSplitting face circuit) :
    (∀ c : E → ℕ, ∃ t k, Mono face c k t) ↔
      ∀ c : E → ℕ, ∃ s : Finset F, ∃ k, circuit s ∧ ∀ t ∈ s, Mono face c k t := by
  classical
  constructor
  · intro ramsey c
    by_contra noCycle
    have layer (k : ℕ) : ∃ b : E → Fin 2, ∀ t, Mono face c k t → Split face b t := by
      apply compact_two face (Mono face c k)
      intro s
      let v := s.filter (Mono face c k)
      have absent : ∀ u ⊆ v, ¬ circuit u := by
        intro u sub cu
        exact noCycle ⟨u, k, cu, fun t ht => (Finset.mem_filter.mp (sub ht)).2⟩
      obtain ⟨b, hb⟩ := finiteOK v absent
      exact ⟨b, fun t ht mono => hb t (Finset.mem_filter.mpr ⟨ht, mono⟩)⟩
    choose b hb using layer
    let d : E → ℕ := fun e => Nat.pair (c e) (b (c e) e).val
    obtain ⟨t, l, constOn⟩ := ramsey d
    have pairEq (x : E) (hx : x ∈ face t) :
        (c x, (b (c x) x).val) = Nat.unpair l := by
      simpa only [d, Nat.unpair_pair] using congrArg Nat.unpair (constOn x hx)
    have firstColor (x : E) (hx : x ∈ face t) : c x = l.unpair.1 :=
      congrArg Prod.fst (pairEq x hx)
    have secondColor (x : E) (hx : x ∈ face t) : (b l.unpair.1 x).val = l.unpair.2 := by
      have e := congrArg Prod.snd (pairEq x hx)
      change (b (c x) x).val = l.unpair.2 at e
      simpa only [firstColor x hx] using e
    obtain ⟨x, hx, y, hy, diff⟩ := hb l.unpair.1 t firstColor
    exact diff (Fin.ext ((secondColor x hx).trans (secondColor y hy).symm))
  · intro cycles c
    obtain ⟨s, k, cs, mono⟩ := cycles c
    obtain ⟨t, ht⟩ := nonempty s cs
    exact ⟨t, k, mono t ht⟩

def Closed [DecidableEq E] (face : F → Finset E) (s : Finset F) : Prop :=
  s.Nonempty ∧ ∀ e : E, Even ((s.filter fun t => e ∈ face t).card)

/-- Specialization to exactly the nonempty finite even-incidence families.
The hypothesis is purely a finite bicolourability statement. -/
theorem countable_iff_closed [DecidableEq E] (face : F → Finset E)
    (finiteOK : ∀ s : Finset F,
      (∀ u ⊆ s, (∀ e : E, Even ((u.filter fun t => e ∈ face t).card)) → u = ∅) →
      ∃ b : E → Fin 2, ∀ t ∈ s, Split face b t) :
    (∀ c : E → ℕ, ∃ t k, Mono face c k t) ↔
      ∀ c : E → ℕ, ∃ s : Finset F, ∃ k, Closed face s ∧ ∀ t ∈ s, Mono face c k t := by
  apply recolour_iff face (Closed face) (fun _ h => h.1)
  intro s absent
  apply finiteOK s
  intro u sub even
  by_contra hn
  exact absent u sub ⟨u.eq_empty_or_nonempty.resolve_left hn, even⟩

end W868.TriangleCycle

#print axioms W868.TriangleCycle.compact_two
#print axioms W868.TriangleCycle.recolour_iff
#print axioms W868.TriangleCycle.countable_iff_closed
