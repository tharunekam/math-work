prelude
import SingletonFirstWrap

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw)
open Rule30RingCount (ringRow)

def west (x:Nat→Int→Bool) (j:Int) (t:Nat) := x t (j-(t:Int))

theorem west_tick (x:Nat→Int→Bool) (ux:RuleLaw x) (j:Int) (t:Nat) :
    west x j (t+1)=west x (j-2) t ^^ (west x (j-1) t || west x j t) := by
  unfold west
  rw [ux t (j-((t+1:Nat):Int)),
      show j-((t+1:Nat):Int)-1=(j-2)-(t:Int) by omega,
      show j-((t+1:Nat):Int)=(j-1)-(t:Int) by omega,
      show (j-1)-(t:Int)+1=j-(t:Int) by omega]

private theorem xor_false_iff (a b:Bool) : (a ^^ b)=false ↔ a=b := by
  cases a <;> cases b <;> decide

/-- A white column stays white up to a given time exactly while the two
preceding columns continue to agree. -/
theorem delayed_iff (x:Nat→Int→Bool) (ux:RuleLaw x) (j:Int)
    (initial:west x j 0=false) (h:Nat) :
    (∀t:Nat,t≤h→west x j t=false) ↔
      ∀t:Nat,t<h→west x (j-2) t=west x (j-1) t := by
  constructor
  · intro white t prior
    have next:=white (t+1) (by omega)
    rw [west_tick x ux,white t (by omega),Bool.or_false] at next
    exact (xor_false_iff _ _).mp next
  · intro agree t bound
    induction t with
    | zero=>exact initial
    | succ t ih=>
      rw [west_tick x ux,ih (by omega),Bool.or_false]
      exact (xor_false_iff _ _).mpr (agree t (by omega))

/-- The two left-front traces adjacent to the candidate site detect the
first-wrap correction. -/
theorem first_wrap_iff_adjacent (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (n:Nat) (large:2≤n) :
    (x n 0=ringRow (singleWord n) n 0) ↔
      ∀t:Nat,t+1<n→west x ((n:Int)-3) t=west x ((n:Int)-2) t := by
  rw [first_wrap x ux seed n (by omega)]
  have init:west x ((n:Int)-1) 0=false := by
    simp [west,seed,show (n:Int)-1≠0 by omega]
  have eqv:=delayed_iff x ux ((n:Int)-1) init (n-1)
  rw [show (n:Int)-1-2=(n:Int)-3 by omega,
      show (n:Int)-1-1=(n:Int)-2 by omega] at eqv
  exact ⟨fun h t lt=>eqv.mp (fun i hi=>h i (by omega)) t (by omega),
    fun h i hi=>eqv.mpr (fun t lt=>h t (by omega)) i (by omega)⟩

private def advance (p:Fin 4) : Fin 4 :=
  if p.val=0 then 1 else if p.val=2 then 3 else 2

private def phase : Nat→Fin 4
  | 0=>0
  | t+1=>advance (phase t)

private def prefixBit (p:Fin 4) (j:Int) : Bool :=
  if j<0 then false else
  if p.val=0 then decide (j=0) else
  if p.val=1 then decide (j≤2) else
  if p.val=2 then decide (j=0 ∨ j=1 ∨ j=4) else
  decide (j=0 ∨ j=1 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6)

private theorem table :
    ∀p:Fin 4,∀j:Fin 8,
      prefixBit (advance p) (j.val:Int) =
        prefixBit p ((j.val:Int)-2) ^^
        (prefixBit p ((j.val:Int)-1) || prefixBit p (j.val:Int)) := by
  decide +kernel

private theorem seed_prefix (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (t:Nat) :
    ∀j:Int,j<8→west x j t=prefixBit (phase t) j := by
  induction t with
  | zero=>
    intro j small
    by_cases neg:j<0
    · simp [west,seed,phase,prefixBit,neg,show j≠0 by omega]
    · simp [west,seed,phase,prefixBit,neg]
  | succ t ih=>
    intro j small
    rw [west_tick x ux,ih (j-2) (by omega),ih (j-1) (by omega),ih j small]
    by_cases neg:j<0
    · simp [prefixBit,neg,show j-1<0 by omega,show j-2<0 by omega]
    · let i:Fin 8:=⟨j.toNat,by omega⟩
      have rep:(i.val:Int)=j:=by dsimp [i];omega
      simpa only [rep,phase] using (table (phase t) i).symm

/-- The seventh left-front column stays white at every time. -/
theorem seventh_white (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (t:Nat) : west x 7 t=false := by
  have known:∀p:Fin 4,prefixBit p 7=false:=by decide +kernel
  exact (seed_prefix x ux seed t 7 (by decide)).trans (known (phase t))

/-- The observed equality at circumference eight holds identically for the
canonical singleton seed and has a structural witness for all later tests. -/
theorem circumference_eight (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) : x 8 0=ringRow (singleWord 8) 8 0 :=
  (first_wrap x ux seed 8 (by decide)).mpr (fun t _=>seventh_white x ux seed t)

end Rule30FirstWrap
#print axioms Rule30FirstWrap.west_tick
#print axioms Rule30FirstWrap.delayed_iff
#print axioms Rule30FirstWrap.first_wrap_iff_adjacent
#print axioms Rule30FirstWrap.seventh_white
#print axioms Rule30FirstWrap.circumference_eight
