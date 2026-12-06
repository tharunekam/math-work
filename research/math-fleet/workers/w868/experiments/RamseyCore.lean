import FormalConjectures.ErdosProblems.«595»
import Mathlib.Order.Zorn

namespace W868.RamseyCore

open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex, the vertices removed before it, and a proper colouring of
its neighbourhood among the remaining vertices. -/
private structure Step (G : SimpleGraph V) where
  center : V
  past : Set V
  fresh : center ∉ past
  label : V → ℕ
  proper : ∀ {y z}, y ∉ past → z ∉ past →
    G.Adj center y → G.Adj center z → G.Adj y z → label y ≠ label z

private def before (p q : Step G) : Prop := p.past ⊆ q.past ∧ p.center ∈ q.past

private def marked (P : Set (Step G)) : Set V := {x | ∃ p ∈ P, p.center = x}

private def good (P : Set (Step G)) : Prop :=
  (∀ p ∈ P, p.past ⊆ marked P) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → before p q ∨ before q p

private theorem maximalHistory (G : SimpleGraph V) :
    ∃ P : Set (Step G), Maximal good P := by
  apply zorn_subset {P : Set (Step G) | good P}
  intro chain hgood hchain
  refine ⟨⋃₀ chain, ?_, fun _ h => subset_sUnion_of_mem h⟩
  constructor
  · intro p hp x hx
    obtain ⟨S, hSc, hpS⟩ := mem_sUnion.mp hp
    obtain ⟨q, hqS, hqx⟩ := (hgood hSc).1 p hpS hx
    exact ⟨q, mem_sUnion.mpr ⟨S, hSc, hqS⟩, hqx⟩
  · intro p hp q hq hpq
    obtain ⟨S, hSc, hpS⟩ := mem_sUnion.mp hp
    obtain ⟨T, hTc, hqT⟩ := mem_sUnion.mp hq
    by_cases e : S = T
    · subst T
      exact (hgood hSc).2 p hpS q hqT hpq
    · rcases hchain hSc hTc e with sub | sub
      · exact (hgood hTc).2 p (sub hpS) q hqT hpq
      · exact (hgood hSc).2 p hpS q (sub hqT) hpq

private theorem residual_neighborhood {P : Set (Step G)} (hmax : Maximal good P)
    {x : V} (hx : x ∉ marked P) :
    ¬ ∃ d : V → ℕ, ∀ y ∉ marked P, ∀ z ∉ marked P,
      G.Adj x y → G.Adj x z → G.Adj y z → d y ≠ d z := by
  rintro ⟨d, hd⟩
  let p : Step G := ⟨x, marked P, hx, d, fun hy hz => hd _ hy _ hz⟩
  have old (q : Step G) (hq : q ∈ P) : before q p :=
    ⟨hmax.1.1 q hq, ⟨q, hq, rfl⟩⟩
  have valid : good (insert p P) := by
    constructor
    · intro q hq y hy
      have h : y ∈ marked P := by
        rcases Set.mem_insert_iff.mp hq with rfl | hq
        · exact hy
        · exact hmax.1.1 q hq hy
      obtain ⟨r, hr, e⟩ := h
      exact ⟨r, mem_insert_of_mem _ hr, e⟩
    · intro q hq r hr hne
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · rcases Set.mem_insert_iff.mp hr with rfl | hr
        · exact (hne rfl).elim
        · exact Or.inr (old r hr)
      · rcases Set.mem_insert_iff.mp hr with rfl | hr
        · exact Or.inl (old q hq)
        · exact hmax.1.2 q hq r hr hne
  have le : insert p P ⊆ P := hmax.2 valid (subset_insert p P)
  exact hx ⟨p, le (mem_insert p P), rfl⟩

/-- An edge directed from a marked vertex to a vertex still present at
its removal. The orientation determines which star supplies its colour. -/
private def arc (P : Set (Step G)) (n : ℕ) (x y : V) : Prop :=
  ∃ p ∈ P, p.center = x ∧ y ∉ p.past ∧ p.label y = n

private theorem orient {P : Set (Step G)} (hP : good P)
    {p q : Step G} (hp : p ∈ P) (hq : q ∈ P) (h : q.center ∉ p.past)
    (hne : p.center ≠ q.center) : before p q :=
  (hP.2 p hp q hq (fun e => hne (congrArg Step.center e))).resolve_right
    (fun reverse => h reverse.2)

private theorem fan {P : Set (Step G)} (hP : good P) {n : ℕ} {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (a : arc P n x y) (b : arc P n x z) : False := by
  obtain ⟨p, hp, rfl, hy, ey⟩ := a
  obtain ⟨q, hq, e, hz, ez⟩ := b
  have same : p = q := by
    by_contra diff
    rcases hP.2 p hp q hq diff with f | f
    · exact q.fresh (e.symm ▸ f.2)
    · exact p.fresh (e ▸ f.2)
  subst q
  exact p.proper hy hz xy xz yz (ey.trans ez.symm)

private theorem no_cycle {P : Set (Step G)} (hP : good P) {n : ℕ} {x y z : V}
    (xy : G.Adj x y) (yz : G.Adj y z)
    (a : arc P n x y) (b : arc P n y z) (c : arc P n z x) : False := by
  obtain ⟨p, hp, rfl, hpy, _⟩ := a
  obtain ⟨q, hq, rfl, hqz, _⟩ := b
  obtain ⟨r, hr, rfl, hrx, _⟩ := c
  exact hrx ((orient hP hq hr hqz yz.ne).1 (orient hP hp hq hpy xy.ne).2)

private def starLayer (G : SimpleGraph V) (P : Set (Step G)) (n : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (arc P n x y ∨ arc P n y x)
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private theorem starLayer_free {P : Set (Step G)} (hP : good P) (n : ℕ) :
    (starLayer G P n).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨hxy, a⟩ := xy
  obtain ⟨hxz, b⟩ := xz
  obtain ⟨hyz, c⟩ := yz
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> first
    | exact fan hP hxy hxz hyz a b
    | exact fan hP hxy.symm hyz hxz a c
    | exact fan hP hxz.symm hyz.symm hxy b c
    | exact no_cycle hP hxy hyz a c b
    | exact no_cycle hP hxz hyz.symm b c a

private theorem touches {P : Set (Step G)} (hP : good P) {x y : V}
    (hx : x ∈ marked P) : ∃ n, arc P n x y ∨ arc P n y x := by
  obtain ⟨p, hp, rfl⟩ := hx
  by_cases hy : y ∈ p.past
  · obtain ⟨q, hq, rfl⟩ := hP.1 p hp hy
    have no : p.center ∉ q.past := by
      intro both
      by_cases e : p = q
      · subst q
        exact p.fresh hy
      · rcases hP.2 p hp q hq e with f | f
        · exact q.fresh (f.1 hy)
        · exact p.fresh (f.1 both)
    exact ⟨q.label p.center, Or.inr ⟨q, hq, rfl, no, rfl⟩⟩
  · exact ⟨p.label y, Or.inl ⟨p, hp, rfl, hy, rfl⟩⟩

private def liftLayer {R : Set V} (H : SimpleGraph R) : SimpleGraph V where
  Adj x y := ∃ (hx : x ∈ R) (hy : y ∈ R), H.Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨by
    rintro _ _ ⟨hx, hy, e⟩
    exact ⟨hy, hx, e.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨_, _, e⟩
    exact e.ne rfl⟩

private theorem liftLayer_free {R : Set V} {H : SimpleGraph R} (h : H.CliqueFree 3) :
    (liftLayer H).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨hx, hy, a⟩ := xy
  obtain ⟨_, hz, b⟩ := xz
  obtain ⟨_, _, c⟩ := yz
  exact h {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, c⟩)

private theorem cover_of_residual {P : Set (Step G)} (hP : good P)
    (h : Erdos595.IsCountableUnionOfTriangleFree (G.induce (marked P)ᶜ)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨H, free, cover⟩ := h
  let L (n : ℕ) := if n % 2 = 0 then starLayer G P (n / 2) else liftLayer (H (n / 2))
  refine ⟨L, ?_, ?_⟩
  · intro n
    dsimp only [L]
    split
    · exact starLayer_free hP _
    · exact liftLayer_free (free _)
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro e
      by_cases touched : x ∈ marked P ∨ y ∈ marked P
      · have hit : ∃ n, arc P n x y ∨ arc P n y x := by
          rcases touched with hx | hy
          · exact touches hP hx
          · obtain ⟨n, a⟩ := touches (y := x) hP hy
            exact ⟨n, a.symm⟩
        obtain ⟨n, a⟩ := hit
        refine ⟨2 * n, ?_⟩
        have even : (2 * n) % 2 = 0 := by omega
        have half : (2 * n) / 2 = n := by omega
        rw [show L (2 * n) = starLayer G P n by simp [L, even, half]]
        exact ⟨e, a⟩
      · have hx : x ∈ (marked P)ᶜ := fun h => touched (Or.inl h)
        have hy : y ∈ (marked P)ᶜ := fun h => touched (Or.inr h)
        have a : (G.induce (marked P)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := e
        rw [cover, SimpleGraph.iSup_adj] at a
        obtain ⟨n, a⟩ := a
        refine ⟨2 * n + 1, ?_⟩
        have half : (2 * n + 1) / 2 = n := by omega
        rw [show L (2 * n + 1) = liftLayer (H n) by simp [L, half]]
        exact ⟨hx, hy, a⟩
    · rintro ⟨n, e⟩
      dsimp only [L] at e
      split at e
      · exact e.1
      · obtain ⟨hx, hy, a⟩ := e
        have : (G.induce (marked P)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [cover, SimpleGraph.iSup_adj]
          exact ⟨_, a⟩
        exact this

/-- Every graph resisting all countable triangle-free covers has an induced
subgraph with the same property whose every neighbourhood has uncountable
vertex-chromatic number. -/
theorem exists_induced_ramsey_core (G : SimpleGraph V)
    (resists : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ R : Set V, (¬ Erdos595.IsCountableUnionOfTriangleFree (G.induce R)) ∧
      ∀ x ∈ R, ¬ ∃ d : V → ℕ, ∀ y ∈ R, ∀ z ∈ R,
        G.Adj x y → G.Adj x z → G.Adj y z → d y ≠ d z := by
  obtain ⟨P, hP⟩ := maximalHistory G
  exact ⟨(marked P)ᶜ, fun h => resists (cover_of_residual hP.1 h),
    fun _ hx => residual_neighborhood hP hx⟩

end W868.RamseyCore

#print axioms W868.RamseyCore.exists_induced_ramsey_core
