prelude
import SingletonFirstWrap

namespace Rule30FirstWrap
open Rule30RingCount (ringRow)
open Rule30PairSeparation (RuleLaw light_cone)

/-- The periodic laboratory lift at every time for any word. -/
theorem ring_shift (w:List Bool) (t:Nat) (z:Int) :
    ringRow w t (z+(w.length:Int))=ringRow w t z := by
  induction t generalizing z with
  | zero=>
    change Rule30RingCount.letter w ((-(z+(w.length:Int))%(w.length:Int)).toNat)=_
    rw [show -(z+(w.length:Int))= -z-(w.length:Int) by omega,Int.sub_emod_right] <;> rfl
  | succ t ih=>
    change (ringRow w t (z+(w.length:Int)-1) ^^
      (ringRow w t (z+(w.length:Int)) || ringRow w t (z+(w.length:Int)+1)))=_
    rw [show z+(w.length:Int)-1=z-1+(w.length:Int) by omega,
        show z+(w.length:Int)+1=z+1+(w.length:Int) by omega,ih,ih,ih] <;> rfl

/-- Every deciding bit is available from the same circumference-n ring.
This gives an exact finite-ring formula for the true singleton center at time n. -/
theorem finite_ring_criterion (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (n:Nat) (np:0<n) :
    (x n 0=ringRow (singleWord n) n 0) ↔
      ∀i:Nat,i<n→ringRow (singleWord n) i (-1-(i:Int))=false := by
  rw [first_wrap x ux seed n np]
  have len:(singleWord n).length=n := by simp [singleWord];omega
  have earlier (i:Nat) (small:i<n) :
      x i ((n:Int)-1-(i:Int))=ringRow (singleWord n) i (-1-(i:Int)) := by
    have same:=light_cone x (ringRow (singleWord n)) ux (fun _ _=>rfl) 0
      (1-(n:Int)) ((n:Int)-1) (fun z lo hi=>by
        rw [seed,ring_edges n np z (by omega) (by omega)]
        simp [show z≠ -(n:Int) by omega,show z≠(n:Int) by omega])
      i ((n:Int)-1-(i:Int)) (by omega) (by omega)
    have shifted:=ring_shift (singleWord n) i (-1-(i:Int))
    rw [len,show -1-(i:Int)+(n:Int)=(n:Int)-1-(i:Int) by omega] at shifted
    simpa only [Nat.zero_add] using same.trans shifted
  exact ⟨fun h i hi=>(earlier i hi).symm.trans (h i hi),
    fun h i hi=>(earlier i hi).trans (h i hi)⟩

/-- Enlarging the ring by any positive number of sites gives precisely
the infinite-line observation at its predecessor's first-wrap time. -/
theorem compare_circumferences (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (n m:Nat) (np:0<n) (larger:n<m) :
    (ringRow (singleWord m) n 0=ringRow (singleWord n) n 0) ↔
      ∀i:Nat,i<n→ringRow (singleWord n) i (-1-(i:Int))=false := by
  rw [←before_wrap x ux seed m n larger]
  exact finite_ring_criterion x ux seed n np

end Rule30FirstWrap
#print axioms Rule30FirstWrap.ring_shift
#print axioms Rule30FirstWrap.finite_ring_criterion
#print axioms Rule30FirstWrap.compare_circumferences
