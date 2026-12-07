module
public import FiveColourRejection
public section

namespace Erdos132.NineStarLink
open Erdos132.Coverage Erdos132.FiveColourRejection

/-- Upper-triangle table of an old set extended by one or two specified spokes. -/
structure Star where
  old : Nat
  root : Nat
  two : Bool
  first : Nat
  second : Nat
  between : Nat

@[expose] def arity (s : Star) : Nat := s.old+(if s.two then 2 else 1)

@[expose] def labelAt (s : Star) (i j : Nat) : Fin 5 :=
  let k := if j<s.old then (s.root/5^(edgePos s.old i j))%5
    else if i<s.old then ((if j=s.old then s.first else s.second)/5^i)%5
    else s.between
  ⟨k%5,Nat.mod_lt _ (by decide)⟩

@[expose] def table (s : Star) (i j : Fin (arity s)) := labelAt s i.val j.val

@[expose] def Fits (s : Star) (e : Entry) : Prop :=
  e.old+1=arity s ∧ ∀i j : Fin (e.old+1),i<j →
    board (e.old+1) e.word i j=labelAt s i.val j.val

instance (s : Star) (e : Entry) : Decidable (Fits s e) := by unfold Fits; infer_instance

structure Rejection where
  first : Nat
  second : Nat
  between : Nat
  entry : Entry

structure Family where
  old : Nat
  root : Nat
  kind : Nat
  prior : Nat
  candidates : List (Nat×Nat)
  live : List Nat
  refusals : List Rejection

@[expose] def shape (f : Family) (w c : Nat) : Star :=
  if f.kind=1 then ⟨f.old,f.root,true,f.prior,w,c⟩ else ⟨f.old,f.root,false,w,0,0⟩

@[expose] def diagram (f : Family) (r : Rejection) : Star :=
  ⟨f.old,f.root,f.kind==1 || f.kind==3,r.first,r.second,r.between⟩

@[expose] def checked (f : Family) : Bool :=
  f.refusals.all (fun r => test r.entry && decide (Fits (diagram f r) r.entry))

@[expose] def pointsTo (s : Star) (r : Rejection) : Bool :=
  (s.first==r.first && s.second==r.second) && s.between==r.between

@[expose] def covers (f : Family) : Bool :=
  f.candidates.all fun wc => f.live.contains wc.1 || f.refusals.any (pointsTo (shape f wc.1 wc.2))

theorem obstruction (f : Family) (h : checked f=true)
    (r : Rejection) (member : r∈f.refusals) : test r.entry=true ∧ Fits (diagram f r) r.entry := by
  obtain ⟨v,fit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r member)
  exact ⟨v,of_decide_eq_true fit⟩

theorem transition (f : Family) (stage : f.kind<3) (ok : covers f=true)
    (w c : Nat) (mem : (w,c)∈f.candidates) :
    w∈f.live ∨ ∃r∈f.refusals, shape f w c=diagram f r := by
  have q := List.all_eq_true.mp ok (w,c) mem
  rcases Bool.or_eq_true_iff.mp q with yes|no
  · exact Or.inl (by simpa using yes)
  · obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp no
    right
    refine ⟨r,mem,?_⟩
    obtain ⟨both,three⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    have A : (shape f w c).first=r.first := beq_iff_eq.mp one
    have B : (shape f w c).second=r.second := beq_iff_eq.mp two
    have C : (shape f w c).between=r.between := beq_iff_eq.mp three
    by_cases partner : f.kind=1
    · simp only [shape,if_pos partner] at A B C ⊢
      simp [diagram,partner,A,B,C]
    · have small : f.kind≠3 := by omega
      simp only [shape,if_neg partner] at A B C ⊢
      simp [diagram,partner,small,←A,←B,←C]

end Erdos132.NineStarLink
#print axioms Erdos132.NineStarLink.obstruction
#print axioms Erdos132.NineStarLink.transition
