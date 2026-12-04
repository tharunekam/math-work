/- SPDX-License-Identifier: Apache-2.0
On fixed winning strategies for a triangle-free graph, indefinitely
matching the two observable depths at every cyclic handoff is impossible.
A finite path with all three wins intact reaches a genuine disagreement.
-/
import W19BalancedRoots
namespace W19ForcedMismatch
open W19PlainFinish W19PlainFinish.Script W19PlainWingFanning W19CursorTransfer W19BalancedDescent
  W19CycleTransitions W19BalancedRoots W19ControlShape W19ObservedFrontier W19MarkedCuts

def MoveWin {H} (f : ℕ → ℕ) (P Q R : Pay H) (s t : State H) : Prop :=
  Move s t ∧ Wins f P Q R t

def Mismatch {H} (s : State H) : Prop := (active s).depth false ≠ (active s).depth true

private theorem one {H} (f : ℕ → ℕ) (hf : StrictMono f) (E : Value H → Value H → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False) (P Q R : Pay H)
    (ep : ∀ z,P z → edge E z) (eq : ∀ z,Q z → edge E z) (er : ∀ z,R z → edge E z)
    (s : State H) (hs : Wins f P Q R s) : Mismatch s ∨
      ∃ u : Port H, Handoff (active s) u ∧ MoveWin f P Q R s (step s u) := by
  by_cases e : (active s).depth false=(active s).depth true
  · cases h : (active s).depth false with
    | none =>
      obtain ⟨x,y,z,i,j,k,ab,ac,bc⟩ := exhaustion f hf P Q R (ep none) (eq none) (er none)
        s hs h (e.symm.trans h)
      exact (nt x y z (ep _ ab) (eq _ ac) (er _ bc)).elim
    | some j =>
      obtain ⟨u,lt,tr,win⟩ := continuing f hf P Q R (ep none) (eq none) (er none) s hs
        j h (e.symm.trans h)
      exact Or.inr ⟨u,tr,⟨u,lt,tr,rfl⟩,win⟩
  · exact Or.inl e

theorem fromRound {H} (f : ℕ → ℕ) (hf : StrictMono f) (E : Value H → Value H → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False) (P Q R : Pay H)
    (ep : ∀ z,P z → edge E z) (eq : ∀ z,Q z → edge E z) (er : ∀ z,R z → edge E z)
    (s : State H) (ha : s.phase=.a) (win : Wins f P Q R s) :
    ∃ t, Relation.ReflTransGen (MoveWin f P Q R) s t ∧ Wins f P Q R t ∧ Mismatch t := by
  let path := Relation.ReflTransGen (MoveWin f P Q R)
  let C := fun (o : Ordinal.{0}) => ∀ v : State H, v.phase=.a → rank (v.x.view false)=o →
    Wins f P Q R v → ∃ t, path v t ∧ Wins f P Q R t ∧ Mismatch t
  have prove : ∀ o,C o := by
    intro o
    refine (wellFounded_lt : WellFounded ((·<·) : Ordinal.{0} → Ordinal.{0} → Prop)).induction (C:=C) o ?_
    intro o ih v hv ho hw
    rcases one f hf E nt P Q R ep eq er v hw with bad | ⟨x,m1,h1⟩
    · exact ⟨v,.refl,hw,bad⟩
    let v1 := step v x
    have p1 : path v v1 := Relation.ReflTransGen.single h1
    rcases one f hf E nt P Q R ep eq er v1 h1.2 with bad | ⟨y,_,h2⟩
    · exact ⟨v1,p1,h1.2,bad⟩
    let v2 := step v1 y
    have p2 : path v v2 := p1.tail h2
    rcases one f hf E nt P Q R ep eq er v2 h2.2 with bad | ⟨z,_,h3⟩
    · exact ⟨v2,p2,h2.2,bad⟩
    let v3 := step v2 z
    have p3 : path v v3 := p2.tail h3
    have nextA : v3.phase=.a := by simp [v3,v2,v1,step,hv]
    have sameX : v3.x=x := by simp [v3,v2,v1,step,hv]
    have smaller : rank (v3.x.view false)<o := by
      rw [sameX,←ho]
      simpa [active,hv] using cut_lt (m1 false)
    obtain ⟨t,ht,hw',bad⟩ := ih _ smaller v3 nextA rfl h3.2
    exact ⟨t,p3.trans ht,hw',bad⟩
  exact prove _ s ha rfl win

/-- A concrete reachable disagreement from the genuine unrestricted root.
Each step carries literal original-script child prefixes and a strict common
clock. Every intermediate state reached by a step still wins all three
original terminal predicates. -/
theorem rootMismatch (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ) (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False) (P Q R : Pay (d+1))
    (ep : ∀ z,P z → edge E z) (eq : ∀ z,Q z → edge E z) (er : ∀ z,R z → edge E z)
    (a b c floor : ℕ) (ab : PairTurn f P true (root d) (root d) a)
    (ac : PairTurn f Q true (root d) (root d) b) (bc : PairTurn f R true (root d) (root d) c) :
    ∃ (x y z : Port (d+1)) (t : State (d+1)), floor<x.value ∧ x.value<y.value ∧ y.value<z.value ∧
      Wins f P Q R ⟨.a,x,y,z,y.value,z.value,z.value⟩ ∧
      Relation.ReflTransGen (MoveWin f P Q R) ⟨.a,x,y,z,y.value,z.value,z.value⟩ t ∧
      Wins f P Q R t ∧ Mismatch t := by
  obtain ⟨x,y,z,hx,hy,hz,w⟩ := roots f hf d E nt P Q R ep eq er a b c floor ab ac bc
  obtain ⟨t,h,w',bad⟩ := fromRound f hf E nt P Q R ep eq er _ rfl w
  exact ⟨x,y,z,t,hx,hy,hz,w,h,w',bad⟩

theorem differentReads {H} (s : State H) (bad : Mismatch s) {l r : List Event} {x y : Value H}
    (hl : Reads ((active s).view false) l x) (hr : Reads ((active s).view true) r y)
    (sl : (0::l.filterMap Event.number).Pairwise (·<·)) (sr : (0::r.filterMap Event.number).Pairwise (·<·)) :
    firstDepth l ≠ firstDepth r := by
  have obs := actualObservation (active s).stack
  rw [obs false (active s).value hl sl,obs true (active s).value hr sr]
  exact bad
end W19ForcedMismatch
