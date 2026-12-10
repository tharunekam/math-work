import TwinsDown

/-! # The outer layers give a partial matching
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def fresh (b : Bool) (x : V) : Prop := 22 ≤ x.val ∨ b = true ∧ x = 10
instance (b : Bool) (x : V) : Decidable (fresh b x) := by unfold fresh; infer_instance

def Meet (b : Bool) (R : Inc) (s : Bool) (i j : Fin 12) : Prop :=
  active b i ∧ active b j ∧ side R s (leaf b j) (leaf b i) = true
instance (b : Bool) (R : Inc) (s : Bool) (i j : Fin 12) : Decidable (Meet b R s i j) :=
  by unfold Meet; infer_instance

variable {b : Bool} {R : Inc} {s : Bool} {i j k : Fin 12} {x : V}

theorem Meet.rev (u : Meet b R s i j) : Meet b R (!s) j i := by
  refine ⟨u.2.1,u.1,?_⟩
  rw [side_flip]
  exact u.2.2

theorem Meet.down (u : Meet b R s i j) : Down b R s i (leaf b j) :=
  ⟨(active_ne b j u.2.1 i).symm,u.2.2⟩

theorem Meet.right_unique (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) (v : Meet b R s i k) : j = k :=
  u.rev.down.unique h t v.rev.down

theorem special (t : Trees true R) (s : Bool) {x : V} (pos : x = 1 ∨ x = 11) :
    Down true R s 0 x := by
  rcases pos with rfl|rfl
  · refine ⟨by decide,?_⟩
    have p := t.two (!s) 0
    rw [Bool.not_not] at p
    exact p
  · refine ⟨by decide,?_⟩
    have p := t.three (!s) 1
    rw [side_flip] at p
    exact p

theorem Down.noncentral (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (hi : branch b i) :
    ¬ (b = true ∧ (x = 1 ∨ x = 11)) := by
  rintro ⟨rfl,e⟩
  exact (hi.resolve_left (by decide)) (u.unique h t (special t s e))

theorem occupy (b : Bool) (x : V) :
    x = 0 ∨ (∃ i : Fin 12, x = parent i) ∨
    (∃ i : Fin 3, (b = false ∨ i ≠ 0) ∧ x = Fin.ofNat 35 (1+i.val)) ∨
    (b = true ∧ (x = 1 ∨ x = 11)) ∨ fresh b x ∨
    (∃ j : Fin 12, active b j ∧ x = leaf b j) := by
  revert b x
  decide +kernel

theorem Down.cases (h : ValidInc 35 R) (t : Trees b R) (u : Down b R s i x)
    (hi : branch b i) : fresh b x ∨ ∃ j, Meet b R s i j ∧ x = leaf b j := by
  rcases occupy b x with e | ⟨j,e⟩ | ⟨j,a,e⟩ | e | f | ⟨j,a,e⟩
  · exact ((u.excludes h t).1 e.symm).elim
  · exact (u.noParent h t j e).elim
  · exact (u.noRemote t (e.symm ▸ t.remote s j a)).elim
  · exact (u.noncentral h t hi e).elim
  · exact Or.inl f
  · subst x
    have br : branch b j := (show ∀ c k, active c k → branch c k by decide) b j a
    have ne : parent j ≠ leaf b i :=
      (show ∀ c k l, branch c k → parent l ≠ leaf c k by decide) b i j hi
    have rev : Down b R (!s) j (leaf b i) := by
      refine ⟨ne,?_⟩
      rw [side_flip]
      exact u.2
    have ac : active b i := by
      have f : ∀ c k, branch c k → ¬(c = true ∧ (leaf c k = 1 ∨ leaf c k = 11)) →
          active c k := by decide
      exact f b i hi (rev.noncentral h t br)
    exact Or.inr ⟨j,⟨ac,a,u.2⟩,rfl⟩

theorem Meet.siblings (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) {l : Fin 12} (v : Meet b R s k l)
    (same : parent i = parent k) (common : arm j = arm l) : i = k := by
  by_contra ne
  have jl : j ≠ l := by
    intro e
    subst l
    exact ne (u.down.unique h t v.down)
  have a := u.down.link t
  have d := v.down.link t
  rw [← same] at d
  have bridge (p : Fin 12) : side R s (leaf b p) (parent p) = true := by
    have e := t.last (!s) p
    rwa [side_flip] at e
  have both (p : Fin 12) : side R s (arm p) (parent p) = true := by
    have e := t.back (!s) p
    rwa [side_flip] at e
  have link (p : Fin 12) : linked (side R s) (leaf b p) (arm p) :=
    ⟨(arm_ne b p).symm,parent p,bridge p,both p⟩
  have second := link l
  rw [← common] at second
  have clash := (side_valid h s).sq _ _ _ _ ((leaf_inj b).ne jl) a d (link j) second
  exact (show ∀ p q, parent p ≠ arm q by decide) i j clash

end Cage70.Twins
#print axioms Cage70.Twins.Down.cases
#print axioms Cage70.Twins.Meet.right_unique
#print axioms Cage70.Twins.Meet.siblings
