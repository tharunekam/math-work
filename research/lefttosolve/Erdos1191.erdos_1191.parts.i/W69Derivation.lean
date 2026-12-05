import Mathlib.Computability.ContextFreeGrammar

/-! # Ordered parse forests for Mathlib context-free derivations -/

namespace W69Derivation

variable {T : Type*}

/-- A finite forest parses a sentential form into its terminal yield. A production
node records both its right-hand-side children and the remaining sibling forest.
Empty right-hand sides and unary productions are allowed. -/
inductive Forest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → List T → Prop
  | nil : Forest g [] []
  | terminal (a : T) {s w} (rest : Forest g s w) :
      Forest g (.terminal a :: s) (a :: w)
  | rule (r : ContextFreeRule T g.NT) (member : r ∈ g.rules) {s u v}
      (children : Forest g r.output u) (rest : Forest g s v) :
      Forest g (.nonterminal r.input :: s) (u ++ v)

variable {g : ContextFreeGrammar T}

/-- Cutting the root list of a forest cuts its yield at a corresponding position.
The proof does not assume a unique parse or positive subtree yields. -/
theorem split {p q : List (Symbol T g.NT)} {w : List T}
    (f : Forest g (p ++ q) w) :
    ∃ x y, w = x ++ y ∧ Forest g p x ∧ Forest g q y := by
  induction p generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, f⟩
  | cons a p ih =>
    cases f with
    | terminal a rest =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih rest
      exact ⟨a :: x, y, rfl, .terminal a hx, hy⟩
    | rule r hr children rest =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih rest
      exact ⟨_ ++ x, y, (List.append_assoc _ _ _).symm, .rule r hr children hx, hy⟩

private theorem rewind {u v : List (Symbol T g.NT)} (s : g.Produces u v) :
    ∀ {w}, Forest g v w → Forest g u w := by
  obtain ⟨r, hr, step⟩ := s
  induction step with
  | head rest =>
    intro w parsed
    obtain ⟨x, y, rfl, left, right⟩ := split (p := r.output) (q := rest) parsed
    exact .rule r hr left right
  | cons sym step ih =>
    intro w parsed
    cases parsed with
    | terminal a tail => exact .terminal a (ih tail)
    | rule r' hr' child tail => exact .rule r' hr' child (ih tail)

private theorem rewindDerives {u v : List (Symbol T g.NT)} (d : g.Derives u v) :
    ∀ {w}, Forest g v w → Forest g u w := by
  induction d with
  | refl => intro w f; exact f
  | tail _ step ih => intro w f; exact ih (rewind step f)

private theorem terminals (w : List T) : Forest g (w.map Symbol.terminal) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .terminal a ih

private theorem appendDerives {s t : List (Symbol T g.NT)} {u v : List T}
    (hs : g.Derives s (u.map Symbol.terminal)) (ht : g.Derives t (v.map Symbol.terminal)) :
    g.Derives (s ++ t) ((u ++ v).map Symbol.terminal) := by
  rw [List.map_append]
  exact (ContextFreeGrammar.Derives.append_right hs t).trans
    (ContextFreeGrammar.Derives.append_left ht (u.map Symbol.terminal))

/-- Reading the rules of a finite parse yields a Mathlib rewriting derivation. -/
theorem Forest.derives {s : List (Symbol T g.NT)} {w : List T} (f : Forest g s w) :
    g.Derives s (w.map Symbol.terminal) := by
  induction f with
  | nil => exact Relation.ReflTransGen.refl
  | terminal a _ ih =>
    simpa using ContextFreeGrammar.Derives.append_left ih [Symbol.terminal a]
  | rule r hr _ _ ihChild ihRest =>
    have first : g.Produces [.nonterminal r.input] r.output :=
      ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    exact appendDerives (ContextFreeGrammar.Produces.trans_derives first ihChild) ihRest

/-- The equivalence holds for every sentential form and every terminal yield. -/
theorem derives_iff_forest (s : List (Symbol T g.NT)) (w : List T) :
    g.Derives s (w.map Symbol.terminal) ↔ Forest g s w :=
  ⟨fun h => rewindDerives h (terminals w), Forest.derives⟩

/-- The start-symbol parse semantics is exactly Mathlib's language membership. -/
theorem mem_language_iff_forest (w : List T) :
    w ∈ g.language ↔ Forest g [.nonterminal g.initial] w :=
  derives_iff_forest _ _

end W69Derivation
