prelude
import RingCompletions
import FiniteWhiteFiber

namespace Rule30RingCount
open Rule30RingOverlap (black compatible)
open Rule30PairSeparation (RuleLaw)
open Rule30WhiteProfile (pattern FrontState)

def letter : List Bool→Nat→Bool
  | [],_ => false
  | b::_,0 => b
  | _::w,j+1 => letter w j

private theorem by_index (k:Nat) (f:Nat→Bool) (w:List Bool) :
    matchPrefix k f w ↔ ∀i:Nat,i<k→i<w.length→letter w i=f i := by
  induction k generalizing f w with
  | zero => simp [matchPrefix]
  | succ k ih =>
    cases w with
    | nil => simp [matchPrefix]
    | cons b w =>
      rw [matchPrefix,ih]
      constructor
      · rintro ⟨e,rest⟩ i ik iw
        cases i with
        | zero => exact e
        | succ i => exact rest i (by omega) (by simp at iw;omega)
      · intro all_
        refine ⟨all_ 0 (by omega) (by simp),?_⟩
        intro i ik iw
        exact all_ (i+1) (by omega) (by simp;omega)

def raw (n d:Nat) (w:List Bool) (i:Nat) : Bool :=
  if i=0 then false else if i<n-d then letter w (i-1) else decide (i=n-d)

private theorem template (d i:Nat) :
    pattern d (i+1)=decide (i=d ∨ (d<i ∧ i%2=1)) := by
  simp [pattern]

/-- The counted tail bits, followed by the fixed eastern prefix seen
after cyclic wraparound, agree exactly with the full dynamical template. -/
theorem encoding (n k d:Nat) (w:List Bool) (kp:0<k) (_kn:k≤n) (dp:0<d) (dn:d<n)
    (width:w.length=n-d-1) :
    (∀i:Nat,i<k→raw n d w i=pattern d (i+1)) ↔ accepts n k d w := by
  classical
  let f:=fun j:Nat=>decide (j+1=d ∨ (d<j+1 ∧ (j+1)%2=1))
  change _ ↔ (matchPrefix (k-1) f w ∧ (n<d+k→compatible n k d))
  rw [by_index]
  constructor
  · intro full
    constructor
    · intro i ik iw
      have v:=full (i+1) (by omega)
      simpa [raw,template,f,show i+1<n-d by omega] using v
    · intro over
      have pinned:=full (n-d) (by omega)
      have on:black d (n-d) := by
        simpa [raw,template,black,show n-d≠0 by omega] using pinned.symm
      refine ⟨dp,dn,over,on,?_⟩
      intro i il hi
      have v:=full i hi
      simpa [raw,template,black,show i≠0 by omega,show ¬i<n-d by omega,show i≠n-d by omega] using v.symm
  · rintro ⟨pre,end_⟩ i ik
    by_cases zero:i=0
    · subst i;simp [raw,template,show 0≠d by omega]
    by_cases inner:i<n-d
    · have v:=pre (i-1) (by omega) (by omega)
      simpa [raw,zero,inner,template,f,show i-1+1=i by omega] using v
    · obtain ⟨_,_,_,on,off⟩:=end_ (by omega)
      by_cases eq:i=n-d
      · subst i
        simpa [raw,zero,template,black] using (show (n-d=d ∨ d<n-d ∧ (n-d)%2=1) from on)
      · have absent:=off i (by omega) ik
        simp [raw,zero,inner,eq,template,show ¬(i=d ∨ d<i ∧ i%2=1) from absent]

/-- Periodic initial configuration in western coordinates. The sole
eastern black at distance d ends the fixed initial eastern prefix. -/
def cyclic (n d:Nat) (w:List Bool) (z:Int) : Bool :=
  raw n d w ((-z % (n:Int)).toNat)

theorem periodic (n d:Nat) (w:List Bool) (z:Int) :
    cyclic n d w (z+(n:Int))=cyclic n d w z := by
  unfold cyclic
  rw [show -(z+(n:Int))= -z-(n:Int) by omega,Int.sub_emod_right]

private theorem west_read (n d:Nat) (w:List Bool) (i:Nat) (hi:i<n) :
    cyclic n d w (-(i:Int))=raw n d w i := by
  unfold cyclic
  rw [Int.neg_neg,Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

private theorem east_read (n d:Nat) (w:List Bool) (i:Nat) (ip:0<i) (hi:i<n) :
    cyclic n d w (i:Int)=raw n d w (n-i) := by
  have eq: -((n-i:Nat):Int)+(n:Int)=(i:Int) := by omega
  rw [←eq,periodic,west_read n d w (n-i) (by omega)]

/-- The Boolean tail score in the enumeration is equivalent to the k
initial white observations of the actual Rule 30 trajectory on the ring. -/
theorem actual (x : Nat→Int→Bool) (law : RuleLaw x) (a n k d:Nat) (w:List Bool)
    (kp:0<k) (kn:k≤n) (dp:0<d) (dn:d<n) (width:w.length=n-d-1)
    (seed:∀z:Int,x a z=cyclic n d w z) :
    (∀t:Nat,t<k→x (a+t) 0=false) ↔ accepts n k d w := by
  have front:FrontState (fun j:Nat=>x a (j:Int)) d := by
    constructor
    · intro i hi
      change x a (i:Int)=false
      rw [seed]
      by_cases zero:i=0
      · subst i;simp [cyclic,raw]
      · rw [east_read n d w i (by omega) (by omega)]
        simp [raw,show n-i≠0 by omega,show ¬n-i<n-d by omega,show n-i≠n-d by omega]
    · change x a (d:Int)=true
      rw [seed,east_read n d w d dp dn]
      simp [raw,show n-d≠0 by omega]
  rw [Rule30WhiteFiber.white_iff x law a d k dp front,←encoding n k d w kp kn dp dn width]
  constructor <;> intro side i hi
  · simpa only [seed,west_read n d w i (by omega)] using side i hi
  · rw [seed,west_read n d w i (by omega)]
    exact side i hi

end Rule30RingCount
#print axioms Rule30RingCount.encoding
#print axioms Rule30RingCount.periodic
#print axioms Rule30RingCount.actual
