import EvenPorts

/-! Opposite sides of an original component have equal boundary parity in the half-edge encoding. -/
namespace Ramsey552.ComponentBoundary
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses Ramsey552.CanonicalCount
open Ramsey552.FactorCuts Ramsey552.RestoreComponent Ramsey552.NormalizedOdd
variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

noncomputable def labelOf (v : V) : Option (BC G s) := by
  classical
  exact if h : kind G s v=.u then some (Quotient.mk _ (⟨v,h⟩ : U G s)) else none

theorem label_u (i : U G s) : labelOf G s i.val = some (Quotient.mk _ i) := by
  simp only [labelOf,dif_pos i.property]

theorem labeled_u {v : V} {j : BC G s} (h : labelOf G s v=some j) : kind G s v=.u := by
  classical
  by_cases tag : kind G s v=.u
  · exact tag
  · simp [labelOf,tag] at h

theorem same_label (p : P) (src : kind G s (G.atPort p)=.u)
    (dst : kind G s (G.atPort (G.opposite p))=.u) :
    labelOf G s (G.atPort p)=labelOf G s (G.atPort (G.opposite p)) := by
  let i : U G s := ⟨_,src⟩
  let j : U G s := ⟨_,dst⟩
  have edge : BEdge G s i j := ⟨⟨p,rfl⟩,⟨G.opposite p,rfl⟩,rfl⟩
  change labelOf G s i.val=labelOf G s j.val
  rw [label_u,label_u]
  exact congrArg some (Quotient.sound (show Walk (BEdge G s) i j from .tail (.refl i) edge))

/-- Number of ports from a prescribed original class into one specified component. -/
noncomputable def incoming (ps : Enumeration P) (j : BC G s) (tag : Class) : Nat :=
  num ps.elems (fun p => kind G s (G.atPort p)=tag ∧ labelOf G s (G.atPort (G.opposite p))=some j)

private theorem turn (ps : Enumeration P) (j : BC G s) (tag : Class) :
    incoming G s ps j tag=num ps.elems (fun p=>labelOf G s (G.atPort p)=some j ∧ kind G s (G.atPort (G.opposite p))=tag) := by
  classical
  let pred := fun p => kind G s (G.atPort p)=tag ∧ labelOf G s (G.atPort (G.opposite p))=some j
  have perm := EvenPorts.reverse_sum G ps (fun p=>@ite Nat (pred p) (Classical.propDecidable _) 1 0)
  change num ps.elems pred=_
  unfold num
  calc
    _ = _ := perm
    _ = _ := sumCongr _ _ _ (fun p _ => by simp only [pred,G.involution,and_comm])

/-- The same component contributes equally modulo two to its S and T boundary counts. -/
theorem equal_parity [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P) (j : BC G s)
    (degrees : ∀v,pop G.atPort v ps.elems%2=0) : incoming G s ps j .s%2=incoming G s ps j .t%2 := by
  rw [turn,turn]
  apply EvenPorts.boundary_parity G vs ps (fun v=>labelOf G s v=some j) (fun v=>kind G s v=.s) (fun v=>kind G s v=.t) degrees
  · intro p pclass
    have src := labeled_u G s pclass
    cases dest : kind G s (G.atPort (G.opposite p)) with
    | s =>
      have no : labelOf G s (G.atPort (G.opposite p))≠some j := fun h => by have x:=labeled_u G s h; rw [dest] at x; cases x
      simp [no]
    | t =>
      have no : labelOf G s (G.atPort (G.opposite p))≠some j := fun h => by have x:=labeled_u G s h; rw [dest] at x; cases x
      simp [no]
    | u =>
      have destination := (same_label G s p src dest).symm.trans pclass
      simp [destination]
  · rintro v ⟨hs,ht⟩; rw [hs] at ht; cases ht

#print axioms label_u
#print axioms same_label
#print axioms equal_parity
end Ramsey552.ComponentBoundary
