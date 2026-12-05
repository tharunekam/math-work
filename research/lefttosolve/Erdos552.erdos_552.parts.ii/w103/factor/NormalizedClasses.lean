import GlobalNormalize
import FullCoreCount
import TerminalCounting

namespace Ramsey552.NormalizedClasses
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.FiniteRestore
open Ramsey552.CloudContraction Ramsey552.CoreEmbedding Ramsey552.TerminalPairs Ramsey552.CanonicalCount

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)
abbrev Ambient := Live (target G s)
abbrev AEdge := Residual G (target G s)
abbrev AC := Quotient (pathSetoid (AEdge G s) (GlobalNormalize.symm G (target G s)))

def isolated (x : Ambient G s) : Prop :=
  match x.val with
  | .inr q => kind G s (G.atDummy q)=.s
  | .inl p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s

abbrev Iso := {z : Ambient G s // isolated G s z}

theorem lonely (z : Iso G s) (y : Ambient G s) : Walk (AEdge G s) z.val y ↔ y=z.val := by
  obtain ⟨⟨v,hv⟩,hz⟩ := z
  cases v with
  | inr q =>
    obtain ⟨hq,comp⟩ := isolatedSDummy G s q hz
    exact (comp y).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | inl p =>
    obtain ⟨hp,comp⟩ := isolatedST G s p hz.1 hz.2
    exact (comp y).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem notIsoCore (c : Core G s) : ¬isolated G s (embed G s c) := by
  rcases c with ⟨i,v⟩
  cases v with
  | port p => simp [isolated,embed,p.property,i.property]
  | dummy q => simp [isolated,embed,q.property,i.property]
  | leaf r => simp [isolated,embed,r.property.2,i.property]

/-- Complete classification of every surviving gadget token. -/
theorem alternatives (x : Ambient G s) : isolated G s x ∨
    (∃ p, kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.t ∧
      x.val=.inl p) ∨ ∃ c : Core G s, embed G s c=x := by
  obtain ⟨v,hv⟩ := x
  cases v with
  | inl p =>
    cases tag : kind G s (G.atPort p) with
    | s => exact False.elim (hv tag)
    | u => exact .inr (.inr ⟨⟨⟨G.atPort p,tag⟩,.port ⟨p,rfl⟩⟩,rfl⟩)
    | t =>
      cases oth : kind G s (G.atPort (G.opposite p)) with
      | s => exact .inl ⟨tag,oth⟩
      | t => exact .inr (.inl ⟨p,tag,oth,rfl⟩)
      | u => exact .inr (.inr ⟨⟨⟨G.atPort (G.opposite p),oth⟩,.leaf ⟨p,tag,rfl⟩⟩,rfl⟩)
  | inr q =>
    cases tag : kind G s (G.atDummy q) with
    | s => exact .inl tag
    | t => exact False.elim (hv tag)
    | u => exact .inr (.inr ⟨⟨⟨G.atDummy q,tag⟩,.dummy ⟨q,rfl⟩⟩,rfl⟩)

abbrev BEdge (i j : U G s) := ∃ p q, crossing G s i j p q
theorem baseSymm (i j : U G s) (h : BEdge G s i j) : BEdge G s j i := by
  obtain ⟨p,q,eq⟩ := h
  change G.opposite p.val=q.val at eq
  exact ⟨q,p,(congrArg G.opposite eq).symm.trans (G.involution p.val)⟩
abbrev BC := Quotient (pathSetoid (BEdge G s) (baseSymm G s))

private theorem occupied (i : U G s) : Nonempty (Ports G s i) ∧ Nonempty (Dummies G s i) := by
  classical
  have hu := i.property
  unfold kind at hu
  split at hu
  · rename_i ports
    split at hu
    · rename_i dummies
      obtain ⟨p,hp,_⟩ := ports
      obtain ⟨q,hq,_⟩ := dummies
      exact ⟨⟨⟨p,hp⟩⟩,⟨⟨q,hq⟩⟩⟩
    · contradiction
  · contradiction

noncomputable def root (i : U G s) : Core G s := ⟨i,.port (Classical.choice (occupied G s i).1)⟩

theorem ambientBase (x y : Core G s) :
    Walk (AEdge G s) (embed G s x) (embed G s y) ↔ Walk (BEdge G s) x.1 y.1 :=
  (fullReachability G s x y).trans (normalizedCoreReachability
    (fun i => Classical.choice (occupied G s i).1) (fun i => Classical.choice (occupied G s i).2)
    (attach G s) (crossing G s) x y)

noncomputable def baseClass (k : BC G s) : AC G s :=
  Quotient.liftOn k (fun i => Quotient.mk _ (embed G s (root G s i)))
    (fun _ _ eq => Quotient.sound (s:=pathSetoid (AEdge G s) _) ((ambientBase G s _ _).mpr eq))

theorem baseClassInj (k k' : BC G s) : baseClass G s k=baseClass G s k' → k=k' := by
  induction k using Quotient.ind with
  | _ a =>
    induction k' using Quotient.ind with
    | _ b =>
      intro eq
      have w : Walk (AEdge G s) (embed G s (root G s a)) (embed G s (root G s b)) :=
        Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
      exact Quotient.sound (s:=pathSetoid (BEdge G s) _) ((ambientBase G s _ _).mp w)

theorem coreLabel (c : Core G s) :
    Quotient.mk (pathSetoid (AEdge G s) _) (embed G s c) = baseClass G s (Quotient.mk _ c.1) := by
  apply Quotient.sound (s:=pathSetoid (AEdge G s) _)
  exact (ambientBase G s c (root G s c.1)).mpr (.refl _)

noncomputable def label : Sum (Iso G s) (BC G s) → AC G s
  | .inl a => Quotient.mk _ a.val
  | .inr k => baseClass G s k

private theorem sep (a : Iso G s) (k : BC G s) : label G s (.inl a) ≠ label G s (.inr k) := by
  induction k using Quotient.ind with
  | _ b =>
    intro eq
    have w : Walk (AEdge G s) a.val (embed G s (root G s b)) :=
      Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
    have no := notIsoCore G s (root G s b)
    rw [(lonely G s a _).mp w] at no
    exact no a.property

theorem labelInj (x y : Sum (Iso G s) (BC G s)) (eq : label G s x=label G s y) : x=y := by
  cases x with
  | inl a =>
    cases y with
    | inr k => exact False.elim (sep G s a k eq)
    | inl b =>
      apply congrArg Sum.inl
      have w : Walk (AEdge G s) a.val b.val := Quotient.exact (s:=pathSetoid (AEdge G s) _) eq
      exact Subtype.ext ((lonely G s a _).mp w).symm
  | inr k => cases y with
    | inl a => exact False.elim (sep G s a k eq.symm)
    | inr b => exact congrArg Sum.inr (baseClassInj G s _ _ eq)

#print axioms alternatives
#print axioms ambientBase
#print axioms coreLabel
#print axioms labelInj
end Ramsey552.NormalizedClasses
