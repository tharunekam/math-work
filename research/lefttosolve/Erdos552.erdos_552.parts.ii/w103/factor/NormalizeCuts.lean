import RestoreCases

namespace Ramsey552.NormalizeCuts
open Ramsey552.RestoreCases Ramsey552.RestoreComponent

inductive Class where
  | s | t | u
  deriving DecidableEq

/-- The normalized deletion is determined only by the original live set. -/
noncomputable def kind {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (v : V) : Class := by
  classical
  exact if ∃ p, G.atPort p = v ∧ start (.inl p) then
      if ∃ q, G.atDummy q = v ∧ start (.inr q) then .u else .t
    else .s

def target {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop) : Tok P Q → Prop
  | .inl p => kind G start (G.atPort p) ≠ .s
  | .inr q => kind G start (G.atDummy q) ≠ .t

/-- Directly verifies that normalization is by restoration only. -/
theorem extendsStart {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (x : Tok P Q) (hx : start x) : target G start x := by
  classical
  cases x with
  | inl p =>
    have hp : ∃ r, G.atPort r=G.atPort p ∧ start (.inl r) := ⟨p,rfl,hx⟩
    by_cases h : ∃ r, G.atDummy r=G.atPort p ∧ start (.inr r) <;>
      simp [target,kind,hp,h]
  | inr q =>
    have hq : ∃ r, G.atDummy r=G.atDummy q ∧ start (.inr r) := ⟨q,rfl,hx⟩
    by_cases h : ∃ r, G.atPort r=G.atDummy q ∧ start (.inl r) <;>
      simp [target,kind,hq,h]

private theorem witnesses {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)
    (v : V) (hu : kind G start v = .u) :
    (∃ p, G.atPort p=v ∧ start (.inl p)) ∧ (∃ q, G.atDummy q=v ∧ start (.inr q)) := by
  classical
  unfold kind at hu
  split at hu
  · rename_i h
    split at hu
    · exact ⟨h,by assumption⟩
    · contradiction
  · contradiction

private def widen {V P Q : Type} {G : Gadget V P Q} {live : Tok P Q → Prop} {x n}
    (A : Anchors G live x n) (size : n≤2) : Anchors G live x 2 :=
  ⟨A.representatives,Nat.le_trans A.bound size,A.incident,A.covers⟩

/-- Any intermediate residual set between the initial and normalized sets
admits every remaining restoration, in any order. The concrete anchors
are actual surviving neighbors, and there are at most two. -/
noncomputable def next {V P Q : Type} (G : Gadget V P Q) (start live : Tok P Q → Prop)
    (contains : ∀ x, start x → live x)
    (within : ∀ x, live x → target G start x)
    (x : Tok P Q) (allowed : target G start x) : Anchors G live x 2 := by
  classical
  cases x with
  | inl p =>
    cases hk : kind G start (G.atPort p) with
    | s => exact False.elim (allowed hk)
    | t =>
      apply widen (tPort G live p ?_) (by decide)
      intro q e hq
      have no := within (.inr q) hq
      change kind G start (G.atDummy q) ≠ .t at no
      exact no (e ▸ hk)
    | u =>
      have both := witnesses G start _ hk
      let p₀ := Classical.choose both.1
      let q₀ := Classical.choose both.2
      have hp := (Classical.choose_spec both.1).1
      have lp := (Classical.choose_spec both.1).2
      have hq := (Classical.choose_spec both.2).1
      have lq := (Classical.choose_spec both.2).2
      exact uPort G live p p₀ q₀ (contains _ lp) (contains _ lq) hp hq
  | inr q =>
    cases hk : kind G start (G.atDummy q) with
    | s =>
      apply widen (sDummy G live q ?_) (by decide)
      intro p e hp
      have no := within (.inl p) hp
      change kind G start (G.atPort p) ≠ .s at no
      exact no (e.symm ▸ hk)
    | t => exact False.elim (allowed hk)
    | u =>
      have both := witnesses G start _ hk
      let p₀ := Classical.choose both.1
      let q₀ := Classical.choose both.2
      have hp := (Classical.choose_spec both.1).1
      have lp := (Classical.choose_spec both.1).2
      have hq := (Classical.choose_spec both.2).1
      have lq := (Classical.choose_spec both.2).2
      exact widen (uDummy G live q q₀ p₀ (contains _ lq) (contains _ lp) hq hp) (by decide)


def insertToken {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) (z : Tok P Q) : Prop :=
  z=a ∨ live z

/-- The option-type one-vertex construction is the actual residual graph
of the full gadget after restoring the token. -/
def inserted {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) :
    Option (Live live) → Live (insertToken live a)
  | none => ⟨a,.inl rfl⟩
  | some x => ⟨x.val,.inr x.property⟩

theorem insertedInjective {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q) (dead : ¬live a)
    (x y : Option (Live live)) (eq : inserted live a x = inserted live a y) : x=y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some z =>
      have e : a=z.val := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact False.elim (dead (by rw [e]; exact z.property))
  | some z =>
    cases y with
    | none =>
      have e : z.val=a := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact False.elim (dead (by rw [← e]; exact z.property))
    | some w =>
      have e : z.val=w.val := congrArg (fun t : Live (insertToken live a) => t.val) eq
      exact congrArg some (Subtype.ext e)

theorem insertedSurjective {P Q : Type} (live : Tok P Q → Prop) (a : Tok P Q)
    (y : Live (insertToken live a)) : ∃ x, inserted live a x=y := by
  rcases y with ⟨z,h⟩
  rcases h with eq | hz
  · subst z; exact ⟨none,rfl⟩
  · exact ⟨some ⟨z,hz⟩,rfl⟩

private theorem noLoop {V P Q : Type} (G : Gadget V P Q) (a : Tok P Q) : ¬Adj G a a := by
  cases a with
  | inl p => intro he; exact G.external p (congrArg G.atPort he)
  | inr _ => exact id

theorem insertedAdjacency {V P Q : Type} (G : Gadget V P Q) (live : Tok P Q → Prop)
    (a : Tok P Q) (x y : Option (Live live)) :
    Added (Residual G live) (Link G live a) x y ↔
      Residual G (insertToken live a) (inserted live a x) (inserted live a y) := by
  cases x with
  | none => cases y with
    | none => exact ⟨False.elim,fun h => False.elim (noLoop G a h)⟩
    | some _ => rfl
  | some z => cases y with
    | none => exact ⟨adjSymm G a z.val,adjSymm G z.val a⟩
    | some _ => rfl

#print axioms insertedInjective
#print axioms insertedSurjective
#print axioms insertedAdjacency

#print axioms extendsStart
#print axioms next
end Ramsey552.NormalizeCuts
