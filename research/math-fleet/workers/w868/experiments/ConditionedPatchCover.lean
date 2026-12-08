import W868Draft.ActualPatchCover

/-!
# Conditioned finite-patch lifts and countable families of detecting graphs.
-/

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
