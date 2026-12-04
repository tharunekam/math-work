/- SPDX-License-Identifier: Apache-2.0
Any three jointly unacceptable winning pair payoffs, started on a
transitive board of shared physical cursors, reach an oriented 3-cycle
after finitely many genuine source moves on the same subsequence.
-/
import W19TournamentGame
import W19BalancedRoots
namespace W19DirectedCycle
open W19PlainFinish W19PlainFinish.Script W19PlainWingFanning W19CursorTransfer W19PredictedHeader
  W19BalancedDescent W19ExclusiveDescent W19TournamentGame W19ControlShape
open W19CycleTransitions (Pay)

def Cyclic {H} (s : Board H) : Prop := s.abLeft=s.bcLeft ∧ s.acLeft=(!s.abLeft)

theorem cycle_iff {H} (s : Board H) : Cyclic s ↔ ∀ o, ¬source s o := by
  have fixed : (∀ o, ¬source s o) ↔ ¬source s .a ∧ ¬source s .b ∧ ¬source s .c := by
    constructor
    · exact fun h => ⟨h .a,h .b,h .c⟩
    · rintro ⟨a,b,c⟩ o
      cases o with
      | a => exact a
      | b => exact b
      | c => exact c
  rw [fixed]
  obtain ⟨x,y,z,a,b,c,i,j,k⟩ := s
  cases i <;> cases j <;> cases k <;> simp [Cyclic,source]

abbrev RankTriple := RankPair ×ₗ (RankPair ×ₗ RankPair)
noncomputable def height {H} (s : Board H) : RankTriple :=
  toLex (measure s.x,toLex (measure s.y,measure s.z))

theorem lowers {H} (s : Board H) (o : Owner) (u : Port H) (r : HeaderReader)
    (h : PartialHandoff (seat s o) u r) : height (update s r u o)<height s := by
  cases o with
  | a => exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (decreases h))
  | b => exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (Or.inl (decreases h))⟩)
  | c => exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,decreases h⟩)⟩)

def PlayStep {H} (f : ℕ → ℕ) (P Q R : Pay H) (s t : Board H) : Prop :=
  ∃ (o : Owner) (r : HeaderReader) (u : Port H), source s o ∧ boardClock s<u.value ∧
    PartialHandoff (seat s o) u r ∧ t=update s r u o ∧ win f P Q R t

theorem constraint {H} (f : ℕ → ℕ) (hf : StrictMono f) (P Q R : Pay H)
    (bp : ¬P none) (bq : ¬Q none) (br : ¬R none)
    (s : Board H) (initial : win f P Q R s) :
    Accepted P Q R ∨ ∃ t, Relation.ReflTransGen (PlayStep f P Q R) s t ∧ win f P Q R t ∧ Cyclic t := by
  classical
  let C := fun (m : RankTriple) => ∀ s : Board H, height s=m → win f P Q R s →
    Accepted P Q R ∨ ∃ t, Relation.ReflTransGen (PlayStep f P Q R) s t ∧ win f P Q R t ∧ Cyclic t
  have ind : ∀ m,C m := by
    intro m
    refine (wellFounded_lt : WellFounded ((·<·) : RankTriple → RankTriple → Prop)).induction (C:=C) m ?_
    intro m ih v he vw
    by_cases cycle : Cyclic v
    · exact Or.inr ⟨v,.refl,vw,cycle⟩
    obtain ⟨o,ho⟩ : ∃ o, source v o := by
      by_contra! no
      exact cycle ((cycle_iff v).mpr no)
    rcases atSource f hf P Q R bp bq br v vw o ho with success | ⟨r,u,gt,tr,w⟩
    · exact Or.inl success
    have ed : PlayStep f P Q R v (update v r u o) := ⟨o,r,u,ho,gt,tr,rfl,w⟩
    rcases ih _ ((lowers v o u r tr).trans_eq he) _ rfl w with success | ⟨t,run,ww,cy⟩
    · exact Or.inl success
    · exact Or.inr ⟨t,run.head ed,ww,cy⟩
  exact ind _ s rfl initial

/-- An actual one-reader physical leaf first enters every reached cyclic
board from an acyclic predecessor. A both-reader leaf makes the previous
source a sink and leaves another owner in charge of both incident turns. -/
theorem entry_exclusive {H} {s : Board H} {r u o} (src : source s o) (cy : Cyclic (update s r u o)) :
    r≠HeaderReader.both := by
  intro eq
  subst r
  cases o <;> cases h : s.abLeft <;> cases h' : s.acLeft <;> cases h'' : s.bcLeft <;>
    simp [Cyclic,source,update,HeaderReader.reads,h,h',h''] at *

theorem fromRoots (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ) (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z,E x y → E x z → E y z → False) (P Q R : Pay (d+1))
    (ep : ∀ z,P z → edge E z) (eq : ∀ z,Q z → edge E z) (er : ∀ z,R z → edge E z)
    (a b c floor : ℕ) (ab : PairTurn f P true (root d) (root d) a)
    (ac : PairTurn f Q true (root d) (root d) b) (bc : PairTurn f R true (root d) (root d) c) :
    ∃ (x y z : Port (d+1)) (s t : Board (d+1)) (o : Owner) (r : HeaderReader) (u : Port (d+1)),
      floor<x.value ∧ x.value<y.value ∧ y.value<z.value ∧
      Relation.ReflTransGen (PlayStep f P Q R) ⟨x,y,z,y.value,z.value,z.value,true,true,true⟩ s ∧
      win f P Q R s ∧ source s o ∧ boardClock s<u.value ∧ PartialHandoff (seat s o) u r ∧
      r≠.both ∧ t=update s r u o ∧ win f P Q R t ∧ Cyclic t := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := W19BalancedRoots.roots f hf d E nt P Q R ep eq er a b c floor ab ac bc
  let start : Board (d+1) := ⟨x,y,z,y.value,z.value,z.value,true,true,true⟩
  have w : win f P Q R start := h
  rcases constraint f hf P Q R (ep none) (eq none) (er none) start w with yes | ⟨t,run,wt,cy⟩
  · obtain ⟨u,v,w,i,j,k,p,q,r⟩ := yes
    exact (nt u v w (ep _ p) (eq _ q) (er _ r)).elim
  · obtain eq'|⟨s,past,o,r,u,src,gt,pr,et,wt'⟩ := run.cases_tail
    · subst t
      have impossible : ¬ Cyclic start := by simp [Cyclic,start]
      exact (impossible cy).elim
    · have ws : win f P Q R s := by
        rcases past.cases_tail with eqs|⟨v,_,o',r',u',_,_,_,_,ws⟩
        · exact eqs ▸ w
        · exact ws
      exact ⟨x,y,z,s,t,o,r,u,hx,hy,hz,past,ws,src,gt,pr,entry_exclusive src (et ▸ cy),et,wt',cy⟩
end W19DirectedCycle
