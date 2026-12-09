import GhostEdge
import GhostDeletion

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPhysical

open WastlundGhostEdge WastlundGhostDeletion

variable {R C K : Type*} [DecidableEq R] [DecidableEq C]

def rowId (e : Option R × C) : R ⊕ C := e.1.elim (.inr e.2) Sum.inl

def physical (r : R ⊕ C) (c : C) : Option R × C :=
  (Sum.elim some (fun _ => none) r,c)

theorem physical_rowId (e : Option R × C) : physical (rowId e) e.2 = e := by
  rcases e with ⟨o,c⟩
  cases o <;> rfl

def rows (s : Finset (Option R × C)) (hs : Legal s) : s ↪ R ⊕ C := by
  refine ⟨fun e => rowId e.val,?_⟩
  rintro ⟨⟨o,c⟩,hc⟩ ⟨⟨p,d⟩,hd⟩ e
  apply Subtype.ext
  cases o with
  | none =>
    cases p with
    | none => exact hs.col hc hd (Sum.inr.inj e)
    | some q => cases e
  | some q =>
    cases p with
    | none => cases e
    | some u => exact hs.row hc hd (by simp) (congrArg some (Sum.inl.inj e))

def cols (s : Finset (Option R × C)) (hs : Legal s) : s ↪ C :=
  ⟨fun e => e.val.2,fun i j h => Subtype.ext (hs.col i.property j.property h)⟩

def respects (r : K ↪ R ⊕ C) (c : K ↪ C) : Prop := ∀ i y, r i = Sum.inr y → y = c i

theorem respectsRows (s : Finset (Option R × C)) (hs : Legal s) : respects (rows s hs) (cols s hs) := by
  rintro ⟨⟨o,c⟩,hc⟩ y h
  cases o with
  | none => exact (Sum.inr.inj h).symm
  | some r => cases h

def edges [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) : Finset (Option R × C) :=
  Finset.univ.map ⟨fun i => physical (r i) (c i),fun i j h => c.injective (congrArg Prod.snd h)⟩

theorem edges_legal [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) (h : respects r c) :
    Legal (edges r c) := by
  classical
  constructor
  · rintro _ _ hi hj hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    have e := c.injective hc
    subst j
    rfl
  · rintro _ _ hi hj hn hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    have he : r i = r j := by
      cases h₁ : r i with
      | inr d => exact (hn (by simp [physical,h₁])).elim
      | inl a =>
        cases h₂ : r j with
        | inr d => simp [physical,h₁,h₂] at hr
        | inl b => exact congrArg Sum.inl (Option.some.inj (by simpa [physical,h₁,h₂] using hr))
    have eq := r.injective he
    subst j
    rfl

theorem edgesCard [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) :
    (edges r c).card = Fintype.card K := by simp [edges]

theorem roundtrip (s : Finset (Option R × C)) (hs : Legal s) :
    edges (rows s hs) (cols s hs) = s := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    have he : i.val = e := (physical_rowId i.val).symm.trans hi
    exact he ▸ i.property
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e,he⟩, Finset.mem_univ _,physical_rowId e⟩

theorem price [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) (w : R → C → ℝ) (x : C → ℝ) :
    amount w x (edges r c) = ∑ i, (physical (r i) (c i)).1.elim (x (c i)) (fun y => w y (c i)) := by
  classical
  unfold amount edges
  exact Finset.sum_map _ _ _

end WastlundGhostPhysical
