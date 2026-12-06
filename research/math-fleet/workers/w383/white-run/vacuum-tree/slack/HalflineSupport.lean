import ClockGeometry

namespace Rule30VacuumGap
open Rule30PairSeparation Rule30AdaptiveRun Rule30LeftClocks

def leftSeed (x : Nat→Int→Bool) := x 0 0=true ∧ ∀z, z<0 → x 0 z=false

theorem left_edge (x : Nat→Int→Bool) (seed : leftSeed x) (law : RuleLaw x) (a : Nat) :
    x a (-(a:Int))=true ∧ ∀z, z< -(a:Int) → x a z=false := by
  induction a with
  | zero => simpa [leftSeed] using seed
  | succ a ih =>
    constructor
    · rw [law,ih.2 _ (by omega),ih.2 _ (by omega),show -((a+1:Nat):Int)+1= -(a:Int) by omega,ih.1]
      rfl
    · intro z lo
      rw [law,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

theorem moving_right (x : Nat→Int→Bool) (law : RuleLaw x) (a : Nat) (r : Int)
    (on : x a r=true) (off : ∀z, r<z → x a z=false) (p : Nat) :
    x (a+p) (r+(p:Int))=true ∧ ∀z, r+(p:Int)<z → x (a+p) z=false := by
  induction p with
  | zero => simpa using And.intro on off
  | succ p ih =>
    rw [show a+(p+1)=(a+p)+1 by omega]
    constructor
    · rw [law,show r+((p+1:Nat):Int)-1=r+(p:Int) by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    · intro z hi
      rw [law,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

theorem last_black (f : Nat→Bool) (on : f 0=true) (B : Nat) :
    ∃b, b≤B ∧ f b=true ∧ ∀j, b<j → j≤B → f j=false := by
  induction B with
  | zero => exact ⟨0,by omega,on,by intro j p q; omega⟩
  | succ B ih =>
    cases h : f (B+1) with
    | true => exact ⟨B+1,by omega,h,by intro j p q; omega⟩
    | false =>
      obtain ⟨b,lim,one,rest⟩:=ih
      refine ⟨b,by omega,one,?_⟩
      intro j above below
      by_cases e : j=B+1
      · simpa only [e] using h
      · exact rest j above (by omega)

theorem base (x : Nat→Int→Bool) (seed : leftSeed x) (law : RuleLaw x) (t : Nat) :
    site x 0 t=false ∧ site x 1 t=false := by
  unfold site
  constructor <;> apply (left_edge x seed law t).2 <;> omega

theorem offset (x : Nat→Int→Bool) (j a : Nat) :
    site x (j+2) a = x a ((j:Int)-(a:Int)) := by
  unfold site
  rw [show ((j+2:Nat):Int)-2=(j:Int) by omega]

end Rule30VacuumGap
#print axioms Rule30VacuumGap.left_edge
#print axioms Rule30VacuumGap.moving_right
#print axioms Rule30VacuumGap.last_black
