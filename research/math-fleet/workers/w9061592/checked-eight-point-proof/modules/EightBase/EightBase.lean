import EightGeometry
import Mathlib

/-!
The ordered-variable encoding and the local packet clauses follow Marcus Buffett’s
canonical nine-point certificate at proofs/Erdos107.erdos_107.R1.H1.R1.H1.lean (blob
e3a3ef508d6265a6cf07e957423a160dada53cae). This eight-point formula also forbids
four-caps. The terminal theorem converts quadruple convexity into the chord
condition of Matt Dorman’s reduction, PR 219346.
-/

namespace OMA.Pentagon8
open Std.Sat Std.Tactic.BVDecide
abbrev P := Fin 8

abbrev Tri := P × P × P

def triples : List Tri := [
  (0, 1, 2),
  (0, 1, 3),
  (0, 1, 4),
  (0, 1, 5),
  (0, 1, 6),
  (0, 1, 7),
  (0, 2, 3),
  (0, 2, 4),
  (0, 2, 5),
  (0, 2, 6),
  (0, 2, 7),
  (0, 3, 4),
  (0, 3, 5),
  (0, 3, 6),
  (0, 3, 7),
  (0, 4, 5),
  (0, 4, 6),
  (0, 4, 7),
  (0, 5, 6),
  (0, 5, 7),
  (0, 6, 7),
  (1, 2, 3),
  (1, 2, 4),
  (1, 2, 5),
  (1, 2, 6),
  (1, 2, 7),
  (1, 3, 4),
  (1, 3, 5),
  (1, 3, 6),
  (1, 3, 7),
  (1, 4, 5),
  (1, 4, 6),
  (1, 4, 7),
  (1, 5, 6),
  (1, 5, 7),
  (1, 6, 7),
  (2, 3, 4),
  (2, 3, 5),
  (2, 3, 6),
  (2, 3, 7),
  (2, 4, 5),
  (2, 4, 6),
  (2, 4, 7),
  (2, 5, 6),
  (2, 5, 7),
  (2, 6, 7),
  (3, 4, 5),
  (3, 4, 6),
  (3, 4, 7),
  (3, 5, 6),
  (3, 5, 7),
  (3, 6, 7),
  (4, 5, 6),
  (4, 5, 7),
  (4, 6, 7),
  (5, 6, 7)]

abbrev Quad := P × P × P × P

def quads : List Quad := [
  (0, 1, 2, 3),
  (0, 1, 2, 4),
  (0, 1, 2, 5),
  (0, 1, 2, 6),
  (0, 1, 2, 7),
  (0, 1, 3, 4),
  (0, 1, 3, 5),
  (0, 1, 3, 6),
  (0, 1, 3, 7),
  (0, 1, 4, 5),
  (0, 1, 4, 6),
  (0, 1, 4, 7),
  (0, 1, 5, 6),
  (0, 1, 5, 7),
  (0, 1, 6, 7),
  (0, 2, 3, 4),
  (0, 2, 3, 5),
  (0, 2, 3, 6),
  (0, 2, 3, 7),
  (0, 2, 4, 5),
  (0, 2, 4, 6),
  (0, 2, 4, 7),
  (0, 2, 5, 6),
  (0, 2, 5, 7),
  (0, 2, 6, 7),
  (0, 3, 4, 5),
  (0, 3, 4, 6),
  (0, 3, 4, 7),
  (0, 3, 5, 6),
  (0, 3, 5, 7),
  (0, 3, 6, 7),
  (0, 4, 5, 6),
  (0, 4, 5, 7),
  (0, 4, 6, 7),
  (0, 5, 6, 7),
  (1, 2, 3, 4),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 7),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 6, 7),
  (1, 3, 4, 5),
  (1, 3, 4, 6),
  (1, 3, 4, 7),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 6, 7),
  (1, 4, 5, 6),
  (1, 4, 5, 7),
  (1, 4, 6, 7),
  (1, 5, 6, 7),
  (2, 3, 4, 5),
  (2, 3, 4, 6),
  (2, 3, 4, 7),
  (2, 3, 5, 6),
  (2, 3, 5, 7),
  (2, 3, 6, 7),
  (2, 4, 5, 6),
  (2, 4, 5, 7),
  (2, 4, 6, 7),
  (2, 5, 6, 7),
  (3, 4, 5, 6),
  (3, 4, 5, 7),
  (3, 4, 6, 7),
  (3, 5, 6, 7),
  (4, 5, 6, 7)]

abbrev Five := P × P × P × P × P

def fives : List Five := [
  (0, 1, 2, 3, 4),
  (0, 1, 2, 3, 5),
  (0, 1, 2, 3, 6),
  (0, 1, 2, 3, 7),
  (0, 1, 2, 4, 5),
  (0, 1, 2, 4, 6),
  (0, 1, 2, 4, 7),
  (0, 1, 2, 5, 6),
  (0, 1, 2, 5, 7),
  (0, 1, 2, 6, 7),
  (0, 1, 3, 4, 5),
  (0, 1, 3, 4, 6),
  (0, 1, 3, 4, 7),
  (0, 1, 3, 5, 6),
  (0, 1, 3, 5, 7),
  (0, 1, 3, 6, 7),
  (0, 1, 4, 5, 6),
  (0, 1, 4, 5, 7),
  (0, 1, 4, 6, 7),
  (0, 1, 5, 6, 7),
  (0, 2, 3, 4, 5),
  (0, 2, 3, 4, 6),
  (0, 2, 3, 4, 7),
  (0, 2, 3, 5, 6),
  (0, 2, 3, 5, 7),
  (0, 2, 3, 6, 7),
  (0, 2, 4, 5, 6),
  (0, 2, 4, 5, 7),
  (0, 2, 4, 6, 7),
  (0, 2, 5, 6, 7),
  (0, 3, 4, 5, 6),
  (0, 3, 4, 5, 7),
  (0, 3, 4, 6, 7),
  (0, 3, 5, 6, 7),
  (0, 4, 5, 6, 7),
  (1, 2, 3, 4, 5),
  (1, 2, 3, 4, 6),
  (1, 2, 3, 4, 7),
  (1, 2, 3, 5, 6),
  (1, 2, 3, 5, 7),
  (1, 2, 3, 6, 7),
  (1, 2, 4, 5, 6),
  (1, 2, 4, 5, 7),
  (1, 2, 4, 6, 7),
  (1, 2, 5, 6, 7),
  (1, 3, 4, 5, 6),
  (1, 3, 4, 5, 7),
  (1, 3, 4, 6, 7),
  (1, 3, 5, 6, 7),
  (1, 4, 5, 6, 7),
  (2, 3, 4, 5, 6),
  (2, 3, 4, 5, 7),
  (2, 3, 4, 6, 7),
  (2, 3, 5, 6, 7),
  (2, 4, 5, 6, 7),
  (3, 4, 5, 6, 7)]

def convex (a b c d : Bool) := (a == b) && (c == d)
def valid (a b c d : Bool) : Prop :=
  (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)

def quadColor (col : P → P → P → Bool) : Quad → Bool
  | (a,b,c,d) => convex (col a b c) (col a b d) (col a c d) (col b c d)

def label (col : P → P → P → Bool) (i : ℕ) : Bool :=
  if i < triples.length then
    let (a,b,c) := triples.getD i default
    col a b c
  else quadColor col (quads.getD (i-triples.length) default)

def tv (a b c : P) := triples.idxOf (a,b,c)
def qv (q : Quad) := triples.length + quads.idxOf q

lemma onTri (col : P → P → P → Bool) {a b c : P} (h : (a,b,c) ∈ triples) :
    label col (tv a b c) = col a b c := by
  simp [label,tv,List.idxOf_lt_length_iff.mpr h,List.getD_eq_getElem?_getD,List.getElem?_idxOf h]

lemma onQuad (col : P → P → P → Bool) {q : Quad} (h : q ∈ quads) :
    label col (qv q) = quadColor col q := by
  simp [label,qv,List.getD_eq_getElem?_getD,List.getElem?_idxOf h]

def localRules (a b c d q : ℕ) : List (CNF.Clause ℕ) := [

  [(a, true), (b, true), (c, true), (d, true), (q, true)],

  [(a, true), (b, true), (c, false), (d, true)],

  [(a, true), (b, true), (c, false), (d, false), (q, true)],

  [(a, true), (b, false), (c, true), (d, true)],

  [(a, true), (b, false), (c, true), (d, false)],

  [(a, true), (b, false), (c, false), (d, true)],

  [(a, false), (b, true), (c, true), (d, false)],

  [(a, false), (b, true), (c, false), (d, true)],

  [(a, false), (b, true), (c, false), (d, false)],

  [(a, false), (b, false), (c, true), (d, true), (q, true)],

  [(a, false), (b, false), (c, true), (d, false)],

  [(a, false), (b, false), (c, false), (d, false), (q, true)]]

lemma localRules_hold (s : ℕ → Bool) (a b c d q : ℕ)
    (hs : valid (s a) (s b) (s c) (s d)) (hq : s q = convex (s a) (s b) (s c) (s d)) :
    ∀ cl ∈ localRules a b c d q, cl.eval s = true := by
  simp only [localRules, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, CNF.Clause.eval_cons, CNF.Clause.eval_nil]
  rw [hq]
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> cases hd : s d <;>
    simp_all [valid, convex]

def quadRules : Quad → List (CNF.Clause ℕ)
  | (a,b,c,d) => localRules (tv a b c) (tv a b d) (tv a c d) (tv b c d) (qv (a,b,c,d))

def faces : Five → List Quad
  | (a,b,c,d,e) => [(a,b,c,d),(a,b,c,e),(a,b,d,e),(a,c,d,e),(b,c,d,e)]

def vertices : Five → Finset P
  | (a,b,c,d,e) => {a,b,c,d,e}

def excludeFive (f : Five) : CNF.Clause ℕ := (faces f).map (fun q => (qv q,false))


def excludeCap : Quad → CNF.Clause ℕ
  | (a,b,c,d) => [(tv a b c, true), (tv a b d, true), (tv a c d, true), (tv b c d, true)]

def formula : CNF ℕ :=
  ⟨(((quads.flatMap quadRules) ++ (fives.map excludeFive)) ++ (quads.map excludeCap)).toArray⟩

def goodQuad : Quad → Prop
  | (a,b,c,d) => a < b ∧ b < c ∧ c < d ∧
    (a,b,c) ∈ triples ∧ (a,b,d) ∈ triples ∧ (a,c,d) ∈ triples ∧ (b,c,d) ∈ triples

instance (q : Quad) : Decidable (goodQuad q) := by unfold goodQuad; infer_instance

lemma quadTable : ∀ q ∈ quads, goodQuad q := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (show quads.all (fun q => decide (goodQuad q)) = true by decide +kernel) q hq)

def ascFive : Five → Prop
  | (a,b,c,d,e) => a < b ∧ b < c ∧ c < d ∧ d < e
instance (f : Five) : Decidable (ascFive f) := by unfold ascFive; infer_instance

lemma fiveTable (f : Five) (hf : f ∈ fives) : (vertices f).card = 5 ∧
    (∀ q ∈ faces f, q ∈ quads) ∧
    (∀ a ∈ vertices f, ∀ b ∈ vertices f, ∀ c ∈ vertices f, ∀ d ∈ vertices f,
      a < b → b < c → c < d → (a,b,c,d) ∈ faces f) := by
  have good := List.all_eq_true.mp (show fives.all (fun f => (decide (ascFive f) && ((vertices f).card == 5)) &&
    (faces f).all (fun q => quads.contains q)) = true by decide +kernel) f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at good
  obtain ⟨⟨hs,hcard⟩, hq⟩ := good
  refine ⟨hcard, hq, ?_⟩
  · obtain ⟨u,v,w,x,y⟩ := f
    change u < v ∧ v < w ∧ w < x ∧ x < y at hs
    intro a ha b hb c hc d hd hab hbc hcd
    simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    simp only [faces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    grind (splits := 40)


theorem satisfiable_of_counterexample (col : P → P → P → Bool)
    (orient : ∀ a b c d : P, a < b → b < c → c < d →
      valid (col a b c) (col a b d) (col a c d) (col b c d))
    (hcap : ¬ ∃ D : Finset P, D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → col i j k = false)
    (hno : ¬ ∃ S : Finset P, S.card = 5 ∧ ∀ j ∈ S,
      ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ col i j k = false) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ col a j c = true))) :
    formula.eval (label col) = true := by
  simp only [formula, CNF.eval, List.all_toArray, List.all_eq_true, List.mem_append,
    List.mem_flatMap, List.mem_map]
  intro cl hcl
  rcases hcl with (⟨⟨a,b,c,d⟩, hq, hcl⟩ | ⟨f, hf, rfl⟩) | ⟨⟨a,b,c,d⟩, hq, rfl⟩
  · obtain ⟨hab,hbc,hcd,h₁,h₂,h₃,h₄⟩ := quadTable _ hq
    apply localRules_hold _ _ _ _ _ _ _ _ cl hcl
    · rw [onTri col h₁, onTri col h₂, onTri col h₃, onTri col h₄]
      exact orient a b c d hab hbc hcd
    · rw [onQuad col hq, onTri col h₁, onTri col h₂, onTri col h₃, onTri col h₄]
      rfl
  · obtain ⟨hc, hfaces, hsub⟩ := fiveTable _ hf
    simp only [excludeFive, CNF.Clause.eval, List.any_map, Function.comp_def, List.any_eq_true]
    by_contra! hall
    apply hno
    refine ⟨vertices f, hc, EightPentagon.chord_consistency col _ ?_⟩
    intro a ha b hb c hcv d hd hab hbc hcd
    have hq := hsub a ha b hb c hcv d hd hab hbc hcd
    have h := hall (a,b,c,d) hq
    rw [onQuad col (hfaces _ hq)] at h
    simpa [quadColor, convex] using h
  · obtain ⟨hab,hbc,hcd,h₁,h₂,h₃,h₄⟩ := quadTable _ hq
    simp only [excludeCap, CNF.Clause.eval_cons, CNF.Clause.eval_nil,
      onTri col h₁, onTri col h₂, onTri col h₃, onTri col h₄,
      Bool.or_eq_true, Bool.false_eq_true, or_false, beq_iff_eq]
    exact EightPentagon.positive_face col hcap hab hbc hcd

end OMA.Pentagon8

#print axioms OMA.Pentagon8.satisfiable_of_counterexample
