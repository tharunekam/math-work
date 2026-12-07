import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

namespace W868.EdgeDetectingLifts

open SimpleGraph

universe u v

/-- If countably many maps detect every edge of `G` somewhere in `H`, a
countable triangle-free edge cover of `H` pulls back to one of `G`. The maps
may identify vertices and need not preserve edges outside the detected ones. -/
theorem pullback_cover {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : ℕ → V → W)
    (detects : ∀ x y, G.Adj x y → ∃ n, H.Adj (f n x) (f n y))
    (covered : Erdos595.IsCountableUnionOfTriangleFree H) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨K, free, union⟩ := covered
  let layer (ij : ℕ × ℕ) : SimpleGraph V := G ⊓ (K ij.2).comap (f ij.1)
  have safe (ij : ℕ × ℕ) : (layer ij).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    exact free ij.2 {f ij.1 x, f ij.1 y, f ij.1 z}
      (is3Clique_triple_iff.mpr ⟨xy.2, xz.2, yz.2⟩)
  refine ⟨fun n => layer (Nat.unpair n), fun n => safe (Nat.unpair n), ?_⟩
  ext x y
  rw [iSup_adj]
  constructor
  · intro edge
    obtain ⟨n, hit⟩ := detects x y edge
    rw [union, iSup_adj] at hit
    obtain ⟨j, hj⟩ := hit
    refine ⟨Nat.pair n j, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨edge, hj⟩
  · rintro ⟨_, h⟩
    exact h.1

end W868.EdgeDetectingLifts

#print axioms W868.EdgeDetectingLifts.pullback_cover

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

set_option autoImplicit false
set_option warningAsError true

namespace W868.VertexSupports

variable {I V : Type*}

theorem countable_exhaustion {s : Set I} (hc : s.Countable) :
    ∃ F : ℕ → Finset I, Monotone F ∧
      ∀ i : I, i ∈ s ↔ ∃ n, i ∈ F n := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨f, hf⟩ := hc.exists_eq_range hs
    refine ⟨fun n => (Finset.range n).image f, ?_, ?_⟩
    · exact (Finset.image_mono f).comp Finset.range_mono
    · intro i
      rw [hf]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
      · rintro ⟨n, hn⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
        exact ⟨k, rfl⟩
  · refine ⟨fun _ => ∅, monotone_const, ?_⟩
    intro i
    constructor
    · intro hi
      exact (hs ⟨i, hi⟩).elim
    · rintro ⟨n, hn⟩
      simp at hn

theorem vertex_support_exhaustions (S : V → Set I) (hc : ∀ v, (S v).Countable) :
    ∃ F : V → ℕ → Finset I, (∀ v, Monotone (F v)) ∧
      (∀ v i, i ∈ S v ↔ ∃ n, i ∈ F v n) ∧
      ∀ u v (K : Finset I), (↑K : Set I) ⊆ S u ∪ S v →
        ∃ n, (↑K : Set I) ⊆ (↑(F u n) : Set I) ∪ (↑(F v n) : Set I) := by
  classical
  choose F monoF covers using fun v => countable_exhaustion (hc v)
  refine ⟨F, monoF, covers, ?_⟩
  intro u v K hK
  have point (i : K) : ∃ n, i.val ∈ F u n ∨ i.val ∈ F v n := by
    rcases hK i.property with hu | hv
    · obtain ⟨n, hn⟩ := (covers u i.val).mp hu
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := (covers v i.val).mp hv
      exact ⟨n, Or.inr hn⟩
  choose stage hstage using point
  refine ⟨K.attach.sup stage, ?_⟩
  intro i hi
  let q : K := ⟨i, hi⟩
  have bound : stage q ≤ K.attach.sup stage :=
    Finset.le_sup (f := stage) (Finset.mem_attach K q)
  exact (hstage q).elim (fun h => Or.inl (monoF u bound h)) (fun h => Or.inr (monoF v bound h))

end W868.VertexSupports

#print axioms W868.VertexSupports.countable_exhaustion
#print axioms W868.VertexSupports.vertex_support_exhaustions

set_option autoImplicit false
set_option warningAsError true

namespace W868.FinitePatchLift

variable {V I L : Type*} (T : Template V I L)

/-- Vertex supports may depend on the actual selected graph. They only have
to cover the requirements for edges retained by this assignment. -/
theorem pullback_of_actual_supports (f : I → L) (S : V → Set I) (countable : ∀ v, (S v).Countable)
    (supports : ∀ u v, (selected T f).Adj u v → ∀ p ∈ T.require u v, p.1 ∈ S u ∪ S v)
    (cover : Erdos595.IsCountableUnionOfTriangleFree (lift T)) :
    Erdos595.IsCountableUnionOfTriangleFree (selected T f) := by
  classical
  obtain ⟨F, _, _, together⟩ := W868.VertexSupports.vertex_support_exhaustions S countable
  obtain ⟨maps, detects⟩ := detects_actual_edges T f F (by
    intro u v edge
    let K := (T.require u v).image Prod.fst
    have contained : (K : Set I) ⊆ S u ∪ S v := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact supports u v edge p hp
    obtain ⟨n, hn⟩ := together u v K contained
    exact ⟨n, fun p hp => hn (Finset.mem_image_of_mem Prod.fst hp)⟩)
  exact W868.EdgeDetectingLifts.pullback_cover (selected T f) (lift T) maps detects cover

/-- One assignment with the Ramsey property and point-countable coordinate
covers on actual edges certifies the Ramsey property of the ground patch graph. -/
theorem patch_graph_witness [Inhabited L] (f : I → L) (S : V → Set I)
    (countable : ∀ v, (S v).Countable)
    (supports : ∀ u v, (selected T f).Adj u v → ∀ p ∈ T.require u v, p.1 ∈ S u ∪ S v)
    (safe : ∀ g : I → L, (selected T g).CliqueFree 4)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree (selected T f)) :
    (lift T).CliqueFree 4 ∧ ¬Erdos595.IsCountableUnionOfTriangleFree (lift T) :=
  ⟨lift_cliqueFree T 4 safe, fun h => ramsey (pullback_of_actual_supports T f S countable supports h)⟩

end W868.FinitePatchLift

#print axioms W868.FinitePatchLift.pullback_of_actual_supports
#print axioms W868.FinitePatchLift.patch_graph_witness

set_option autoImplicit false
set_option warningAsError true

namespace W868.FinitePatchLift

variable {V I L : Type*}

/-- Freeze some coordinates at ground values. The remaining finite requirements
are precisely the ones a vertex patch will have to store. -/
noncomputable def condition (T : Template V I L) (b : I → Option L) : Template V I L := by
  classical
  exact
    { graph :=
        { Adj := fun u v => T.graph.Adj u v ∧
            ∀ p ∈ T.require u v, ∀ z, b p.1 = some z → z = p.2
          symm := ⟨by
            rintro u v ⟨edge, fit⟩
            exact ⟨edge.symm, T.symmetric u v ▸ fit⟩⟩
          loopless := ⟨fun _ h => h.1.ne rfl⟩ }
      require := fun u v => (T.require u v).filter fun p => b p.1 = none
      symmetric := fun u v => congrArg (fun s : Finset (I × L) =>
        s.filter fun p => b p.1 = none) (T.symmetric u v) }

theorem selected_condition (T : Template V I L) (b : I → Option L) (f : I → L) :
    selected (condition T b) f = selected T (fun i => (b i).getD (f i)) := by
  classical
  ext u v
  constructor
  · rintro ⟨⟨edge, fixed⟩, rest⟩
    refine ⟨edge, ?_⟩
    intro p hp
    cases h : b p.1 with
    | none =>
      simpa [h] using rest p (Finset.mem_filter.mpr ⟨hp, h⟩)
    | some z => simpa [h] using fixed p hp z h
  · rintro ⟨edge, fits⟩
    refine ⟨⟨edge, ?_⟩, ?_⟩
    · intro p hp z hz
      simpa [hz] using fits p hp
    · intro p hp
      have h := Finset.mem_filter.mp hp
      simpa [h.2] using fits p h.1

/-- Each member of a family of partial assignments gives a separate ground
clique-free graph. The unassigned coordinates may be patched at vertices. -/
theorem conditioned_lift_cliqueFree [Inhabited L] (T : Template V I L)
    (b : I → Option L) (k : ℕ) (safe : ∀ g, (selected T g).CliqueFree k) :
    (lift (condition T b)).CliqueFree k := by
  apply lift_cliqueFree
  intro f
  rw [selected_condition]
  apply safe

/-- Restricting endpoint patches detects one selected edge as soon as their
coordinate sets contain its remaining requirements. -/
theorem lift_adj_of_capture (T : Template V I L) (f : I → L) {u v : V}
    (edge : (selected T f).Adj u v) (a b : Finset I)
    (covers : ∀ p ∈ T.require u v, p.1 ∈ a ∨ p.1 ∈ b) :
    (lift T).Adj (u, restriction a f) (v, restriction b f) := by
  refine ⟨edge.1, ?_, ?_⟩
  · intro i x y hx hy
    exact (mem_restriction.mp hx).2.symm.trans (mem_restriction.mp hy).2
  · intro p hp
    rcases covers p hp with left | right
    · exact Or.inl (mem_restriction.mpr ⟨left, edge.2 p hp⟩)
    · exact Or.inr (mem_restriction.mpr ⟨right, edge.2 p hp⟩)

/-- Countably many potentially different target graphs can be used to detect
the edges of one graph. Both the detecting map and its target may vary. -/
theorem pullback_cover_family {W : Type*} (G : SimpleGraph V)
    (H : ℕ → SimpleGraph W) (maps : ℕ → V → W)
    (detects : ∀ u v, G.Adj u v → ∃ n, (H n).Adj (maps n u) (maps n v))
    (covered : ∀ n, Erdos595.IsCountableUnionOfTriangleFree (H n)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose K free eqn using covered
  let layer (q : ℕ × ℕ) := G ⊓ (K q.1 q.2).comap (maps q.1)
  refine ⟨fun n => layer (Nat.unpair n), ?_, ?_⟩
  · intro n s hs
    obtain ⟨u,v,w,uv,uw,vw,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    let q := Nat.unpair n
    exact free q.1 q.2 {maps q.1 u, maps q.1 v, maps q.1 w}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv.2,uw.2,vw.2⟩)
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      obtain ⟨n, hit⟩ := detects u v h
      rw [eqn n, SimpleGraph.iSup_adj] at hit
      obtain ⟨j, hj⟩ := hit
      refine ⟨Nat.pair n j, ?_⟩
      rw [Nat.unpair_pair]
      exact ⟨h, hj⟩
    · rintro ⟨_, h⟩
      exact h.1

/-- Each selected edge may choose its own member of a countable family of
partial assignments. Only the remaining coordinates need countable support
at its endpoints. Some individual patch graph must retain the Ramsey property. -/
theorem exists_conditioned_witness [Inhabited L] (T : Template V I L) (f : I → L)
    (b : ℕ → I → Option L) (S : ℕ → V → Set I)
    (cts : ∀ n v, (S n v).Countable)
    (capture : ∀ u v, (selected T f).Adj u v → ∃ n, ∀ p ∈ T.require u v,
      (∀ z, b n p.1 = some z → z = p.2) ∧
      (b n p.1 = none → p.1 ∈ S n u ∪ S n v))
    (safe : ∀ g, (selected T g).CliqueFree 4)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree (selected T f)) :
    ∃ n, (lift (condition T (b n))).CliqueFree 4 ∧
      ¬Erdos595.IsCountableUnionOfTriangleFree (lift (condition T (b n))) := by
  classical
  by_contra missing
  have covered (n : ℕ) : Erdos595.IsCountableUnionOfTriangleFree (lift (condition T (b n))) :=
    Classical.byContradiction fun h => missing ⟨n, conditioned_lift_cliqueFree T (b n) 4 safe, h⟩
  choose F _ _ together using fun n => W868.VertexSupports.vertex_support_exhaustions (S n) (cts n)
  let target (k : ℕ) := lift (condition T (b (Nat.unpair k).1))
  let maps (k : ℕ) (u : V) := (u, restriction (F (Nat.unpair k).1 u (Nat.unpair k).2) f)
  apply ramsey (pullback_cover_family (selected T f) target maps ?_ fun k => covered (Nat.unpair k).1)
  intro u v edge
  obtain ⟨n, hn⟩ := capture u v edge
  let R := condition T (b n)
  have active : (selected R f).Adj u v := by
    refine ⟨⟨edge.1, fun p hp => (hn p hp).1⟩, ?_⟩
    intro p hp
    exact edge.2 p (Finset.mem_filter.mp hp).1
  let coords := (R.require u v).image Prod.fst
  have subset : (coords : Set I) ⊆ S n u ∪ S n v := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have h := Finset.mem_filter.mp hp
    exact (hn p h.1).2 h.2
  obtain ⟨k, hk⟩ := together n u v coords subset
  refine ⟨Nat.pair n k, ?_⟩
  simp only [target,maps,Nat.unpair_pair]
  exact lift_adj_of_capture R f active _ _ (fun p hp => hk (Finset.mem_image_of_mem Prod.fst hp))

end W868.FinitePatchLift

#print axioms W868.FinitePatchLift.selected_condition
#print axioms W868.FinitePatchLift.conditioned_lift_cliqueFree
#print axioms W868.FinitePatchLift.lift_adj_of_capture
#print axioms W868.FinitePatchLift.pullback_cover_family
#print axioms W868.FinitePatchLift.exists_conditioned_witness

set_option autoImplicit false
set_option warningAsError true

namespace W868.LinkedEnvelopes

open SimpleGraph

variable {P V J : Type*}

def envelope (A : P → SimpleGraph V) (C : Set P) : SimpleGraph V :=
  ⨆ p : C, A p.val

theorem mem_envelope (A : P → SimpleGraph V) (C : Set P) (x y : V) :
    (envelope A C).Adj x y ↔ ∃ p ∈ C, (A p).Adj x y := by
  simp [envelope, SimpleGraph.iSup_adj]

/-- If the graphs in a class jointly extend on finite subfamilies, a clique
in their union already occurs in a single extending graph. -/
theorem envelope_cliqueFree (A : P → SimpleGraph V) (C : Set P) (k : ℕ)
    (safe : ∀ p, (A p).CliqueFree k)
    (common : ∀ F : Finset P, (F : Set P) ⊆ C → ∃ q, ∀ p ∈ F, A p ≤ A q) :
    (envelope A C).CliqueFree k := by
  classical
  intro s clique
  let pairs := (s.product s).filter fun t => t.1 ≠ t.2
  have get (t : pairs) : ∃ p ∈ C, (A p).Adj t.val.1 t.val.2 := by
    have h := Finset.mem_filter.mp t.property
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h.1
    exact (mem_envelope A C _ _).mp (clique.isClique hx hy h.2)
  choose p mem edge using get
  let F := Finset.univ.image p
  have subset : (F : Set P) ⊆ C := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem t
  obtain ⟨q,extend⟩ := common F subset
  apply safe q s
  refine ⟨?_,clique.card_eq⟩
  intro x hx y hy ne
  let t : pairs := ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  exact extend (p t) (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩) (edge t)

/-- Only the classes used by the actual graph need to have a countable
enumeration. The full set of available classes may be arbitrarily large. -/
theorem witness_of_active_classes (G : SimpleGraph V) (A : P → SimpleGraph V)
    (classes : J → Set P) (active : ℕ → J)
    (safe : ∀ p, (A p).CliqueFree 4)
    (common : ∀ j (F : Finset P), (F : Set P) ⊆ classes j → ∃ q, ∀ p ∈ F, A p ≤ A q)
    (hit : ∀ x y, G.Adj x y → ∃ n, (envelope A (classes (active n))).Adj x y)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ j, (envelope A (classes j)).CliqueFree 4 ∧
      ¬Erdos595.IsCountableUnionOfTriangleFree (envelope A (classes j)) := by
  classical
  by_contra missing
  apply ramsey
  apply W868.FinitePatchLift.pullback_cover_family G (fun n => envelope A (classes (active n)))
    (fun _ => id) hit
  intro n
  apply Classical.byContradiction
  exact fun bad => missing ⟨active n,envelope_cliqueFree A _ 4 safe (common _),bad⟩

/-- A common class of pure decisions for a countable edge colouring supplies
a ground cover if decisions for finitely many edges can be combined. -/
theorem cover_of_pure_decisions (G : SimpleGraph V) (B : ℕ → P → SimpleGraph V) (C : Set P)
    (safe : ∀ n p, (B n p).CliqueFree 3)
    (common : ∀ n (F : Finset P), (F : Set P) ⊆ C → ∃ q, ∀ p ∈ F, B n p ≤ B n q)
    (decides : ∀ x y, G.Adj x y → ∃ n p, p ∈ C ∧ (B n p).Adj x y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  apply W868.FinitePatchLift.pullback_cover_family G (fun n => envelope (B n) C) (fun _ => id)
  · intro x y edge
    obtain ⟨n,p,hp,h⟩ := decides x y edge
    exact ⟨n,(mem_envelope (B n) C x y).mpr ⟨p,hp,h⟩⟩
  · intro n
    refine ⟨fun _ => envelope (B n) C,fun _ => envelope_cliqueFree (B n) C 3 (safe n) (common n),?_⟩
    simp

end W868.LinkedEnvelopes

#print axioms W868.LinkedEnvelopes.mem_envelope
#print axioms W868.LinkedEnvelopes.envelope_cliqueFree
#print axioms W868.LinkedEnvelopes.witness_of_active_classes
#print axioms W868.LinkedEnvelopes.cover_of_pure_decisions
