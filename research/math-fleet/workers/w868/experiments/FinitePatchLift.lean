import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Image

set_option autoImplicit false
set_option warningAsError true

namespace W868.FinitePatchLift

variable {V I L : Type*}

/-- A finite consistently labelled subset of the coordinates. -/
structure Patch (I L : Type*) where
  entries : Finset (I × L)
  unique : ∀ {i a b}, (i, a) ∈ entries → (i, b) ∈ entries → a = b

def Patch.Agrees (p q : Patch I L) : Prop :=
  ∀ {i a b}, (i, a) ∈ p.entries → (i, b) ∈ q.entries → a = b

def Fits (f : I → L) (s : Finset (I × L)) : Prop :=
  ∀ p ∈ s, f p.1 = p.2

structure Template (V I L : Type*) where
  graph : SimpleGraph V
  require : V → V → Finset (I × L)
  symmetric : ∀ u v, require u v = require v u

variable (T : Template V I L)

def selected (f : I → L) : SimpleGraph V where
  Adj u v := T.graph.Adj u v ∧ Fits f (T.require u v)
  symm := ⟨by
    rintro u v ⟨h, fits⟩
    exact ⟨h.symm, T.symmetric u v ▸ fits⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

/-- A lifted vertex carries only its own finite patch. -/
def lift : SimpleGraph (V × Patch I L) where
  Adj u v := T.graph.Adj u.1 v.1 ∧ u.2.Agrees v.2 ∧
    ∀ p ∈ T.require u.1 v.1, p ∈ u.2.entries ∨ p ∈ v.2.entries
  symm := ⟨by
    rintro u v ⟨a, eq, cover⟩
    refine ⟨a.symm, fun hu hv => (eq hv hu).symm, ?_⟩
    intro p hp
    rw [← T.symmetric u.1 v.1] at hp
    exact (cover p hp).symm⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

/-- All patches in a clique give one consistent assignment, even if the
clique or the coordinate universe is infinite. -/
theorem glue_clique [Inhabited L] {C : Set (V × Patch I L)}
    (clique : (lift T).IsClique C) : ∃ f : I → L, ∀ u ∈ C, Fits f u.2.entries := by
  classical
  let used (i : I) (a : L) := ∃ u ∈ C, (i, a) ∈ u.2.entries
  let f (i : I) := if h : ∃ a, used i a then Classical.choose h else default
  refine ⟨f, ?_⟩
  intro u hu entry he
  obtain ⟨i, b⟩ := entry
  change f i = b
  unfold f
  split
  next h =>
    obtain ⟨v, hv, chosen⟩ := Classical.choose_spec h
    by_cases same : v = u
    · subst v
      exact u.2.unique chosen he
    · exact (clique hv hu same).2.1 chosen he
  next absent => exact (absent ⟨b, u, hu, he⟩).elim

theorem lift_cliqueFree [Inhabited L] (k : ℕ) (safe : ∀ f : I → L, (selected T f).CliqueFree k) :
    (lift T).CliqueFree k := by
  classical
  intro C hC
  obtain ⟨f, fits⟩ := glue_clique T hC.isClique
  have faithful : Set.InjOn Prod.fst (C : Set (V × Patch I L)) := by
    intro a ha b hb same
    exact Classical.byContradiction fun ne => (hC.isClique ha hb ne).1.ne same
  apply safe f (C.image Prod.fst)
  refine ⟨?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have edge := hC.isClique ha hb (fun same => ne (congrArg Prod.fst same))
    refine ⟨edge.1, ?_⟩
    intro p hp
    rcases edge.2.2 p hp with left | right
    · exact fits a ha p left
    · exact fits b hb p right
  · exact (Finset.card_image_of_injOn faithful).trans hC.card_eq

noncomputable def restriction (s : Finset I) (f : I → L) : Patch I L := by
  classical
  refine ⟨s.image (fun i => (i, f i)), ?_⟩
  intro i a b ha hb
  obtain ⟨x, _, eqx⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, eqy⟩ := Finset.mem_image.mp hb
  cases eqx
  cases eqy
  rfl

theorem mem_restriction {s : Finset I} {f : I → L} {p : I × L} :
    p ∈ (restriction s f).entries ↔ p.1 ∈ s ∧ f p.1 = p.2 := by
  classical
  obtain ⟨i, a⟩ := p
  change (i, a) ∈ s.image (fun j => (j, f j)) ↔ _
  simp

/-- Every actually retained edge is detected by some finite-patch lift
when its required coordinates are captured at its endpoints at a common stage. -/
theorem detects_actual_edges (f : I → L) (F : V → ℕ → Finset I)
    (captures : ∀ u v, (selected T f).Adj u v →
      ∃ n, ∀ p ∈ T.require u v, p.1 ∈ F u n ∨ p.1 ∈ F v n) :
    ∃ maps : ℕ → V → V × Patch I L, ∀ u v, (selected T f).Adj u v →
      ∃ n, (lift T).Adj (maps n u) (maps n v) := by
  let maps (n : ℕ) (v : V) := (v, restriction (F v n) f)
  refine ⟨maps, ?_⟩
  intro u v edge
  obtain ⟨n, covers⟩ := captures u v edge
  refine ⟨n, edge.1, ?_, ?_⟩
  · intro i a b ha hb
    exact (mem_restriction.mp ha).2.symm.trans (mem_restriction.mp hb).2
  · intro p hp
    have exactValue := edge.2 p hp
    rcases covers p hp with left | right
    · exact Or.inl (mem_restriction.mpr ⟨left, exactValue⟩)
    · exact Or.inr (mem_restriction.mpr ⟨right, exactValue⟩)

end W868.FinitePatchLift

#print axioms W868.FinitePatchLift.glue_clique
#print axioms W868.FinitePatchLift.lift_cliqueFree
#print axioms W868.FinitePatchLift.detects_actual_edges
