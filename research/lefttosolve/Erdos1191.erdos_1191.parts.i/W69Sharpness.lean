import W69ContextFree
import W69CubicDensity

/-! # The cubic Sidon example in the finite ternary alphabet -/

namespace W69Cubic

open W69Derivation

private def mapSymbol {T U N M : Type*} (f : T → U) (e : N → M) : Symbol T N → Symbol U M
  | .terminal t => .terminal (f t)
  | .nonterminal n => .nonterminal (e n)

private def mapRule {T U N M : Type*} (f : T → U) (e : N → M) (r : ContextFreeRule T N) :
    ContextFreeRule U M := ⟨e r.input, r.output.map (mapSymbol f e)⟩

/-- A map preserving productions takes each finite parse to a parse of its mapped yield. -/
private theorem mapForest {T U : Type*} {g : ContextFreeGrammar T} {h : ContextFreeGrammar U}
    (f : T → U) (e : g.NT → h.NT)
    (hrules : ∀ r ∈ g.rules, mapRule f e r ∈ h.rules) {s w} (hf : Forest g s w) :
    Forest h (s.map (mapSymbol f e)) (w.map f) := by
  induction hf with
  | nil => exact .nil
  | terminal a _ ih => exact .terminal (f a) ih
  | rule r hr _ _ left right =>
    rw [List.map_append]
    exact .rule (mapRule f e r) (hrules r hr) left right

private theorem mapMember {T U : Type*} (g : ContextFreeGrammar T) (h : ContextFreeGrammar U)
    (f : T → U) (e : g.NT → h.NT) (hstart : e g.initial = h.initial)
    (hrules : ∀ r ∈ g.rules, mapRule f e r ∈ h.rules) {w} (hw : w ∈ g.language) :
    w.map f ∈ h.language := by
  apply (mem_language_iff_forest (g := h) _).mpr
  have hf := mapForest (g := g) (h := h) f e hrules ((mem_language_iff_forest (g := g) w).mp hw)
  change Forest h [.nonterminal (e g.initial)] (w.map f) at hf
  rwa [hstart] at hf

private def ternaryDigit (d : ℕ) : Fin 3 := ⟨d % 3, Nat.mod_lt _ (by decide)⟩

private abbrev ternaryGrammar : ContextFreeGrammar (Fin 3) where
  NT := W69Grammar.NT
  initial := W69Grammar.grammar.initial
  rules := W69Grammar.grammar.rules.image (mapRule ternaryDigit id)

private theorem map_val_ternaryDigit (w : List (Fin 3)) :
    (w.map Fin.val).map ternaryDigit = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg₂ List.cons (Fin.ext (Nat.mod_eq_of_lt a.isLt)) ih

/-- The explicit grammar for the six-one construction, after reduction of its
terminal alphabet modulo three, recognizes exactly the canonical family words. -/
theorem digitsOf_isContextFree :
    (W69ContextFree.digitsOf 3 (by decide) family).IsContextFree := by
  refine ⟨ternaryGrammar, ?_⟩
  ext w
  constructor
  · intro hw
    have back : ∀ r ∈ ternaryGrammar.rules,
        mapRule Fin.val id r ∈ W69Grammar.grammar.rules := by decide
    have hn := mapMember ternaryGrammar W69Grammar.grammar Fin.val id rfl back hw
    rw [language_eq] at hn
    obtain ⟨x,hx,he⟩ := hn
    refine ⟨x,hx,?_,?_⟩
    · obtain ⟨a,b,c,rfl⟩ := hx
      rw [mark_eq]
      positivity
    · change w = (Nat.digits 3 x).reverse.map ternaryDigit
      change (Nat.digits 3 x).reverse = List.map Fin.val w at he
      rw [he, map_val_ternaryDigit]
  · rintro ⟨x,hx,_,rfl⟩
    have hw : (Nat.digits 3 x).reverse ∈ W69Grammar.grammar.language := by
      rw [language_eq]
      exact ⟨x,hx,rfl⟩
    exact mapMember W69Grammar.grammar ternaryGrammar ternaryDigit id rfl
      (fun r hr => Finset.mem_image.mpr ⟨r,hr,rfl⟩) hw

/-- One infinite Sidon set satisfies the general ternary context-free
hypothesis and realizes the cubic exponent at an explicit sequence of cutoffs. -/
theorem ternary_context_free_sharpness :
    family.Infinite ∧ IsSidon family ∧ (W69ContextFree.digitsOf 3 (by decide) family).IsContextFree ∧
      ∀ t, (family ∩ Set.Icc 1 (3 ^ (12*t+6) - 1)).ncard = (t+3).choose 3 :=
  ⟨family_infinite, family_isSidon, digitsOf_isContextFree, exact_count⟩

end W69Cubic
