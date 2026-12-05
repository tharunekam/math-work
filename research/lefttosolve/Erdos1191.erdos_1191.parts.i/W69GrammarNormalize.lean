import W69Derivation
import W69CNFDefs

/-! # A finite binary grammar for the positive words of any Mathlib digit grammar -/

namespace W69GrammarNormalize

open W69Derivation

variable {b : ℕ}

private def suffixes {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: s => (a :: s) :: suffixes s

private theorem self_mem_suffixes {α : Type*} (s : List α) : s ∈ suffixes s := by
  cases s <;> simp [suffixes]

private theorem tail_mem_suffixes {α : Type*} {a : α} {s t : List α}
    (h : a :: s ∈ suffixes t) : s ∈ suffixes t := by
  induction t with
  | nil => simp [suffixes] at h
  | cons x t ih =>
    rcases List.mem_cons.mp h with he | ht
    · have e : s = t := (List.cons.inj he).2
      subst s
      exact List.mem_cons_of_mem _ (self_mem_suffixes t)
    · exact List.mem_cons_of_mem _ (ih ht)

private noncomputable def seeds (g : ContextFreeGrammar (Fin b)) :
    Finset (List (Symbol (Fin b) g.NT)) := by
  classical
  exact insert [.nonterminal g.initial]
    ((Finset.univ.image fun d : Fin b => [Symbol.terminal d]) ∪ g.rules.image (·.output))

/-- Only suffixes of productions and singletons for the start and terminals are needed.
The nonterminal type of the source grammar itself may be infinite. -/
noncomputable def catalogue (g : ContextFreeGrammar (Fin b)) :
    Finset (List (Symbol (Fin b) g.NT)) := by
  classical
  exact (seeds g).biUnion fun s => (suffixes s).toFinset

/-- The finite type of sentential forms used as binary-grammar variables. -/
abbrev State (g : ContextFreeGrammar (Fin b)) := ↥(catalogue g)

private theorem seed_mem {g : ContextFreeGrammar (Fin b)} {s}
    (h : s ∈ seeds g) : s ∈ catalogue g := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s, h, List.mem_toFinset.mpr (self_mem_suffixes _)⟩

private theorem tail_mem {g : ContextFreeGrammar (Fin b)} {a s}
    (h : a :: s ∈ catalogue g) : s ∈ catalogue g := by
  classical
  obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨t, ht, List.mem_toFinset.mpr
    (tail_mem_suffixes (List.mem_toFinset.mp hv))⟩

private theorem terminal_mem (g : ContextFreeGrammar (Fin b)) (a : Fin b) :
    [Symbol.terminal a] ∈ catalogue g := by
  classical
  apply seed_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

private theorem rule_mem {g : ContextFreeGrammar (Fin b)} {r} (hr : r ∈ g.rules) :
    r.output ∈ catalogue g := by
  classical
  apply seed_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

/-- A binary production is valid when every pair of child yields can be concatenated
into a yield of the parent state. This also absorbs chains of unit and nullable rules. -/
noncomputable def normalized (g : ContextFreeGrammar (Fin b)) :
    W69CNF.Grammar (State g) b where
  start := ⟨[.nonterminal g.initial], seed_mem (g := g) (by
    classical
    simp [seeds])⟩
  terminal s a := Forest g s.val [a]
  binary s l r := ∀ {u v}, Forest g l.val u → Forest g r.val v → Forest g s.val (u ++ v)

private theorem appendForest {g : ContextFreeGrammar (Fin b)} {s t u v}
    (left : Forest g s u) (right : Forest g t v) : Forest g (s ++ t) (u ++ v) := by
  apply (derives_iff_forest _ _).mp
  rw [List.map_append]
  exact (ContextFreeGrammar.Derives.append_right left.derives t).trans
    (ContextFreeGrammar.Derives.append_left right.derives (u.map Symbol.terminal))

private theorem sound {g : ContextFreeGrammar (Fin b)} {s : State g} {w}
    (h : W69CNF.Generates (normalized g) s w) : Forest g s.val w := by
  induction h with
  | digit h => exact h
  | join prod _ _ left right => exact prod left right

/-- A forest-language inclusion lifts the first binary-grammar production. -/
private theorem liftParse {g : ContextFreeGrammar (Fin b)} {s t : State g} {w}
    (inc : ∀ {v}, Forest g s.val v → Forest g t.val v)
    (h : W69CNF.Generates (normalized g) s w) : W69CNF.Generates (normalized g) t w := by
  cases h with
  | digit h => exact .digit (inc h)
  | join prod hl hr =>
    refine W69CNF.Generates.join ?_ hl hr
    intro u v left right
    exact inc (prod left right)

private theorem complete {g : ContextFreeGrammar (Fin b)} {s w}
    (f : Forest g s w) : ∀ (hs : s ∈ catalogue g), w ≠ [] →
      W69CNF.Generates (normalized g) ⟨s, hs⟩ w := by
  induction f with
  | nil => intro hs hn; exact (hn rfl).elim
  | @terminal a s v rest ih =>
    intro hs _
    cases v with
    | nil => exact .digit (Forest.terminal a rest)
    | cons d ds =>
      have right := ih (tail_mem hs) (by simp)
      have left : W69CNF.Generates (normalized g) ⟨[.terminal a], terminal_mem g a⟩ [a] :=
        .digit (Forest.terminal a Forest.nil)
      exact W69CNF.Generates.join (by
        intro x y hx hy
        exact appendForest hx hy) left right
  | @rule r hr s u v child tail ihChild ihTail =>
    intro hs hn
    by_cases hu : u = []
    · subst u
      have parsed := ihTail (tail_mem hs) hn
      refine liftParse ?_ parsed
      intro word hw
      exact .rule r hr child hw
    · by_cases hv : v = []
      · subst v
        rw [List.append_nil]
        refine liftParse ?_ (ihChild (rule_mem hr) hu)
        intro word hw
        simpa only [List.append_nil] using Forest.rule r hr hw tail
      · exact W69CNF.Generates.join (by
          intro x y left right
          exact Forest.rule r hr left right)
          (ihChild (rule_mem hr) hu) (ihTail (tail_mem hs) hv)

/-- The finite binary grammar produces exactly the positive words of the original grammar. -/
theorem generates_iff_mem (g : ContextFreeGrammar (Fin b)) (w : List (Fin b))
    (hw : w ≠ []) :
    W69CNF.Generates (normalized g) (normalized g).start w ↔ w ∈ g.language := by
  rw [mem_language_iff_forest]
  constructor
  · exact sound
  · intro f
    exact complete f (normalized g).start.property hw

end W69GrammarNormalize
