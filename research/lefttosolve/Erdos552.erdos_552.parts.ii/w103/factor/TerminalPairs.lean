import NormalizeCuts

namespace Ramsey552.TerminalPairs
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts

variable {V P Q : Type}

private theorem lonely {A : Type} {E : A → A → Prop} (x : A)
    (none : ∀ z, ¬E x z) (y : A) : Walk E x y ↔ y=x := by
  constructor
  · intro w
    induction w with
    | refl => rfl
    | tail w e ih => subst_vars; exact False.elim (none _ e)
  · rintro rfl; exact .refl _

/-- A normalized S dummy is an actual isolated component of the full
induced residual graph. -/
theorem isolatedSDummy (G : Gadget V P Q) (start : Tok P Q → Prop) (q : Q)
    (hs : kind G start (G.atDummy q) = .s) :
    let live := target G start
    ∃ hq : live (.inr q), ∀ y : Live live,
      Walk (Residual G live) ⟨.inr q,hq⟩ y ↔ y.val=.inr q := by
  let live := target G start
  have hq : live (.inr q) := by simp [live,target,hs]
  refine ⟨hq,fun y => ?_⟩
  have no (z : Live live) : ¬Residual G live ⟨.inr q,hq⟩ z := by
    rcases z with ⟨v,hv⟩
    cases v with
    | inr _ => exact id
    | inl p =>
      intro e
      change G.atDummy q=G.atPort p at e
      change kind G start (G.atPort p) ≠ .s at hv
      exact hv (e ▸ hs)
  exact (lonely _ no y).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- A normal T port has only its counterpart as a possible neighbor. -/
theorem tNeighbors (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t) (y : Live (target G start)) :
    Link G (target G start) (.inl p) y ↔ y.val=.inl (G.opposite p) := by
  rcases y with ⟨v,hv⟩
  cases v with
  | inl r => simp [Link,Adj,eq_comm]
  | inr q =>
    constructor
    · intro e
      change G.atPort p=G.atDummy q at e
      change kind G start (G.atDummy q)≠.t at hv
      exact False.elim (hv (e ▸ ht))
    · intro eq; cases eq

/-- If the counterpart of a T port lies in S, that surviving T token is
an isolated component. -/
theorem isolatedST (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t)
    (hs : kind G start (G.atPort (G.opposite p)) = .s) :
    let live := target G start
    ∃ hp : live (.inl p), ∀ y : Live live,
      Walk (Residual G live) ⟨.inl p,hp⟩ y ↔ y.val=.inl p := by
  let live := target G start
  have hp : live (.inl p) := by simp [live,target,ht]
  refine ⟨hp,fun y => ?_⟩
  have no (z : Live live) : ¬Residual G live ⟨.inl p,hp⟩ z := by
    intro e
    have hz := z.property
    rw [(tNeighbors G start p ht z).mp e] at hz
    exact hz hs
  exact (lonely _ no y).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The two opposite T ports of a T--T edge constitute a complete
two-token component of the full normalized residual graph. -/
theorem ttComponent (G : Gadget V P Q) (start : Tok P Q → Prop) (p : P)
    (ht : kind G start (G.atPort p) = .t)
    (ho : kind G start (G.atPort (G.opposite p)) = .t) :
    let live := target G start
    ∃ hp : live (.inl p), ∃ _hq : live (.inl (G.opposite p)),
      (.inl p : Tok P Q) ≠ .inl (G.opposite p) ∧
      ∀ y : Live live, Walk (Residual G live) ⟨.inl p,hp⟩ y ↔
        y.val=.inl p ∨ y.val=.inl (G.opposite p) := by
  let live := target G start
  have hp : live (.inl p) := by simp [live,target,ht]
  have hq : live (.inl (G.opposite p)) := by simp [live,target,ho]
  refine ⟨hp,hq,?_,?_⟩
  · intro eq
    have pp := Sum.inl.inj eq
    exact G.external p (congrArg G.atPort pp.symm)
  · intro y
    constructor
    · intro w
      induction w with
      | refl => exact .inl rfl
      | @tail b c w e ih =>
        rcases ih with hb | hb
        · apply Or.inr
          apply (tNeighbors G start p ht c).mp
          change Adj G b.val c.val at e
          rwa [hb] at e
        · apply Or.inl
          have hit : Link G live (.inl (G.opposite p)) c := by
            change Adj G b.val c.val at e
            rwa [hb] at e
          simpa only [G.involution] using (tNeighbors G start (G.opposite p) ho c).mp hit
    · intro h
      rcases h with eq | eq
      · have exactY : y=⟨.inl p,hp⟩ := Subtype.ext eq
        rw [exactY]; exact .refl _
      · have exactY : y=⟨.inl (G.opposite p),hq⟩ := Subtype.ext eq
        rw [exactY]; exact .tail (.refl _) rfl

#print axioms isolatedSDummy
#print axioms tNeighbors
#print axioms isolatedST
#print axioms ttComponent
end Ramsey552.TerminalPairs
