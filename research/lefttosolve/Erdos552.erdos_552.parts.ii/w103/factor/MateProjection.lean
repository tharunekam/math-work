import GadgetCardinality
import RestoreCases

namespace Ramsey552.MateProjection
open Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality

variable {V P Q : Type} (G : Gadget V P Q)

/-- Involutive perfect-matching mate on the actual full half-edge gadget.
Validity of its matched edges is encoded by the exact gadget adjacency. -/
structure PerfectMate where
  mate : Tok P Q → Tok P Q
  involutive : ∀ x, mate (mate x)=x
  adjacent : ∀ x, Adj G x (mate x)

def chosen (M : PerfectMate G) (p : P) := M.mate (.inl p)=.inl (G.opposite p)

private theorem reverseChosen (M : PerfectMate G) (p : P) (h : chosen G M p) :
    chosen G M (G.opposite p) := by
  have back := M.involutive (.inl p)
  rw [show M.mate (.inl p)=.inl (G.opposite p) from h] at back
  simpa [chosen,G.involution] using back

theorem symmetricChoice (M : PerfectMate G) (p : P) : chosen G M p ↔ chosen G M (G.opposite p) := by
  constructor
  · exact reverseChosen G M p
  · intro h;simpa only [G.involution] using reverseChosen G M (G.opposite p) h

private theorem dummyMate (M : PerfectMate G) (q : Q) :
    ∃ p, M.mate (.inr q)=.inl p ∧ G.atPort p=G.atDummy q := by
  have e := M.adjacent (.inr q)
  cases eq : M.mate (.inr q) with
  | inr r => rw [eq] at e; exact False.elim e
  | inl p => rw [eq] at e; exact ⟨p,rfl,e.symm⟩

noncomputable def usedPort (M : PerfectMate G) (q : Q) : P := Classical.choose (dummyMate G M q)

private theorem forward (M : PerfectMate G) (q : Q) : M.mate (.inr q)=.inl (usedPort G M q) :=
  (Classical.choose_spec (dummyMate G M q)).1

private theorem ownerUsed (M : PerfectMate G) (q : Q) : G.atPort (usedPort G M q)=G.atDummy q :=
  (Classical.choose_spec (dummyMate G M q)).2

private theorem backward (M : PerfectMate G) (q : Q) : M.mate (.inl (usedPort G M q))=.inr q := by
  rw [← forward G M];exact M.involutive _

theorem differentPorts (M : PerfectMate G) (q r : Q) (eq : usedPort G M q=usedPort G M r) : q=r := by
  have h := backward G M q
  rw [eq,backward] at h
  exact (Sum.inr.inj h).symm

private theorem notChosen (M : PerfectMate G) (q : Q) : ¬chosen G M (usedPort G M q) := by
  intro eq
  change M.mate (.inl (usedPort G M q))=.inl _ at eq
  rw [backward] at eq
  contradiction

private theorem unused (M : PerfectMate G) (p : P) (h : ¬chosen G M p) : ∃ q, usedPort G M q=p := by
  have e := M.adjacent (.inl p)
  cases m : M.mate (.inl p) with
  | inl r =>
    rw [m] at e
    exact False.elim (h (m.trans (congrArg Sum.inl e.symm)))
  | inr q =>
    have rev := M.involutive (.inl p)
    rw [m,forward] at rev
    exact ⟨q,Sum.inl.inj rev⟩

/-- Counts original selected incidences at every vertex. The unselected
local ports are in bijection with the local dummies. -/
theorem localDegree (M : PerfectMate G) (ps : Enumeration P) (qs : Enumeration Q) (v : V) :
    num ps.elems (fun p => G.atPort p=v ∧ chosen G M p) +
      num qs.elems (fun q => G.atDummy q=v) =
    num ps.elems (fun p => G.atPort p=v) := by
  classical
  let w := fun p => if G.atPort p=v ∧ ¬chosen G M p then 1 else 0
  have supp (p : P) (h : ¬∃ q, usedPort G M q=p) : w p=0 := by
    have yes : chosen G M p := Classical.byContradiction (fun ne => h (unused G M p ne))
    simp [w,yes]
  have onDummy (q : Q) : w (usedPort G M q)=if G.atDummy q=v then 1 else 0 := by
    simp [w,ownerUsed,notChosen]
  have count : sumOn ps.elems w = num qs.elems (fun q => G.atDummy q=v) :=
    (sumImage qs ps (usedPort G M) (differentPorts G M) w supp).trans
      (sumCongr qs.elems _ _ (fun q _ => onDummy q))
  rw [← count]
  unfold num
  rw [← sumAdd]
  apply sumCongr
  intro p _
  by_cases eq : G.atPort p=v <;> by_cases sel : chosen G M p <;> simp [w,eq,sel]

/-- A selection of ordinary original edges, represented by symmetric
opposite incidences, with the prescribed degree at each original vertex. -/
structure OriginalFactor (ps : Enumeration P) (f : V → Nat) where
  selected : P → Prop
  symmetric : ∀ p, selected p ↔ selected (G.opposite p)
  degree : ∀ v, num ps.elems (fun p=>G.atPort p=v ∧ selected p)=f v

def fromPerfectMate [DecidableEq V] (M : PerfectMate G) (ps : Enumeration P) (qs : Enumeration Q)
    (f : V → Nat) (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    OriginalFactor G ps f where
  selected := chosen G M
  symmetric := symmetricChoice G M
  degree := by
    intro v
    have h := localDegree G M ps qs v
    have eq := law v
    rw [popNum,popNum] at eq
    omega

#print axioms symmetricChoice
#print axioms localDegree
#print axioms fromPerfectMate
end Ramsey552.MateProjection
