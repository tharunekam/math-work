import W868Draft.ResilientCoreHost

set_option autoImplicit false
set_option warningAsError true

namespace W868.CountableHK
open SimpleGraph W868.TracePrecolouring W868.InfinitePaletteCore

/-- A proper countable vertex colouring on the edges of H left after deleting D within S. -/
def ProperResidual {X : Type} (H D : SimpleGraph X) (S : Set X) : Prop :=
  ∃ c : X → ℕ, ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ D.Adj x y → c x ≠ c y

/-- Inside each vertex class of a countable partition, finitely many triangle-free
graphs cover all deleted edges. The finite families may vary with the class. -/
def FinitePartDeletion {X : Type} (D : SimpleGraph X) (S : Set X) : Prop :=
  ∃ part : X → ℕ, ∀ p : ℕ, ∃ n : ℕ, ∃ L : Fin n → SimpleGraph X,
    (∀ i, (L i).CliqueFree 3) ∧ ∀ x ∈ S, ∀ y ∈ S,
      part x = p → part y = p → D.Adj x y → ∃ i, (L i).Adj x y

/-- If the remainder is countably vertex-colourable, the deleted edges themselves
retain the original monochromatic induced-copy arrow on S. The intersection
ensures this statement allows D to contain edges outside H. -/
theorem residual_arrow_transfer {A X : Type} (G : SimpleGraph A) (H D : SimpleGraph X)
    (S : Set X) (arrows : Arrow (Contains G H) ℕ S) (proper : ProperResidual H D S) :
    Arrow (Contains G (H ⊓ D)) ℕ S := by
  obtain ⟨χ, hχ⟩ := proper
  intro paint
  let tag (x : X) := Nat.pairEquiv (paint x, χ x)
  obtain ⟨k, e, mem, adj⟩ := arrows tag
  have pair (a : A) : (paint (e a), χ (e a)) = Nat.pairEquiv.symm k :=
    Nat.pairEquiv.injective ((mem a).2.trans (Nat.pairEquiv.apply_symm_apply k).symm)
  refine ⟨(Nat.pairEquiv.symm k).1, e, fun a => ⟨(mem a).1, congrArg Prod.fst (pair a)⟩, ?_⟩
  intro a b
  constructor
  · intro edge
    exact (adj a b).mp edge.1
  · intro ab
    have original := (adj a b).mpr ab
    refine ⟨original, ?_⟩
    by_contra absent
    exact (hχ _ (mem a).1 _ (mem b).1 original absent)
      (congrArg Prod.snd ((pair a).trans (pair b).symm))

theorem finite_part_residual {A X : Type} (G : SimpleGraph A) (H D : SimpleGraph X)
    (S : Set X) (resists : Escapes G) (arrows : Arrow (Contains G H) ℕ S)
    (deletion : FinitePartDeletion D S) : ¬ ProperResidual H D S := by
  intro proper
  obtain ⟨part, bounded⟩ := deletion
  obtain ⟨p, e, mem, adj⟩ := residual_arrow_transfer G H D S arrows proper part
  obtain ⟨n, L, clear, cover⟩ := bounded p
  let pull (i : Fin n) := (L i).comap e
  have clean (i : Fin n) : (pull i).CliqueFree 3 := by
    apply SimpleGraph.CliqueFree.comap (h := clear i)
    exact ⟨⟨⟨e, fun h => h⟩, e.injective⟩⟩
  obtain ⟨a,b,ab,avoid⟩ := finite_escape G resists n pull clean
  have st : (H ⊓ D).Adj (e a) (e b) := (adj a b).mpr ab
  obtain ⟨i,hi⟩ := cover _ (mem a).1 _ (mem b).1 (mem a).2 (mem b).2 st.2
  exact avoid i hi

/-- Each vertex may select its own finite subfamily of the indexed deletion layers
to cover the incident deleted edges. No bound on the size of these subfamilies is required. -/
theorem finite_incident_parts {X : Type} (D : SimpleGraph X) (S : Set X)
    (L : ℕ → SimpleGraph X) (clear : ∀ i, (L i).CliqueFree 3)
    (localCover : ∀ x ∈ S, ∃ p : Finset ℕ, ∀ y ∈ S, D.Adj x y →
      ∃ i ∈ p, (L i).Adj x y) : FinitePartDeletion D S := by
  classical
  let mark (x : X) : Finset ℕ := if h : x ∈ S then (localCover x h).choose else ∅
  let tag (x : X) := Encodable.encode (mark x)
  refine ⟨tag, fun p => ?_⟩
  by_cases live : ∃ z ∈ S, tag z = p
  · obtain ⟨z, _, zp⟩ := live
    let slots := ↥(mark z)
    let e := Fintype.equivFin slots
    refine ⟨Fintype.card slots, fun j => L (e.symm j).val, fun j => clear _, ?_⟩
    intro x hx y hy xp _ xy
    obtain ⟨i, keep, edge⟩ := (localCover x hx).choose_spec y hy xy
    have im : i ∈ mark x := by simpa only [mark, dite_eq_left hx] using keep
    have equal : mark x = mark z := Encodable.encode_injective (xp.trans zp.symm)
    let a : slots := ⟨i, equal ▸ im⟩
    exact ⟨e a, by simpa only [Equiv.symm_apply_apply] using edge⟩
  · refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro x hx _ _ xp _ _
    exact (live ⟨x,hx,xp⟩).elim

/-- In particular, countably many globally indexed triangle-free layers are allowed
when only finitely many layers meet a vertex of S along an edge within S. -/
theorem locally_finite_residual {A X : Type} (G : SimpleGraph A) (H D : SimpleGraph X)
    (S : Set X) (resists : Escapes G) (arrows : Arrow (Contains G H) ℕ S)
    (L : ℕ → SimpleGraph X) (clear : ∀ i, (L i).CliqueFree 3)
    (covers : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → ∃ i, (L i).Adj x y)
    (locallyFinite : ∀ x ∈ S, {i : ℕ | ∃ y ∈ S, (L i).Adj x y}.Finite) :
    ¬ ProperResidual H D S := by
  apply finite_part_residual G H D S resists arrows
  apply finite_incident_parts D S L clear
  intro x hx
  let sites := locallyFinite x hx
  refine ⟨sites.toFinset, ?_⟩
  intro y hy xy
  obtain ⟨i, edge⟩ := covers x hx y hy xy
  exact ⟨i, sites.mem_toFinset.mpr ⟨y,hy,edge⟩, edge⟩

/-- Countably many finite parts strictly extends finite global triangle-free covering. -/
theorem finite_part_strict :
    ∃ (A : Type) (_ : Countable A) (G : SimpleGraph A), G.CliqueFree 4 ∧
      FinitePartDeletion G Set.univ ∧
      ∀ (n : ℕ) (L : Fin n → SimpleGraph A), (∀ i, (L i).CliqueFree 3) →
        ∃ x y, G.Adj x y ∧ ∀ i, ¬ (L i).Adj x y := by
  obtain ⟨A,ca,G,free,hard⟩ := countable_resistant_seed
  let _ : Countable A := ca
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat A
  refine ⟨A,ca,G,free,?_,finite_escape G hard⟩
  refine ⟨code, fun p => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩⟩
  intro x _ y _ xp yp xy
  exact (xy.ne (inj (xp.trans yp.symm))).elim

/-- A single ZFC host works for every safe colouring and every such deletion of its maximum core. -/
theorem countable_partition_resilient_core :
    ∃ (A : Type) (_ : Countable A) (G : SimpleGraph A) (X : Type) (H : SimpleGraph X),
      G.CliqueFree 4 ∧ Escapes G ∧ H.CliqueFree 4 ∧ (∃ d, Good H d) ∧ SmallBackward H ∧
      ∀ c : X → X → ℕ, Good H c →
        InfiniteInside H c (core H c) ∧ Arrow (Contains G H) ℕ (core H c) ∧
        ∀ D : SimpleGraph X, FinitePartDeletion D (core H c) → ¬ ProperResidual H D (core H c) := by
  obtain ⟨A,ca,G,X,H,gfree,hard,hfree,safe,back,allCore⟩ := unconditional_core_host
  refine ⟨A,ca,G,X,H,gfree,hard,hfree,safe,back,?_⟩
  intro c good
  obtain ⟨stable,arrow⟩ := allCore c good
  exact ⟨stable,arrow,fun D parts => finite_part_residual G H D _ hard arrow parts⟩

#print axioms residual_arrow_transfer
#print axioms finite_part_residual
#print axioms finite_incident_parts
#print axioms locally_finite_residual
#print axioms finite_part_strict
#print axioms countable_partition_resilient_core

end W868.CountableHK
