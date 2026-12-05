import Std

/-! Arithmetic for indexing a finite cycle by all integers, including the wraparound edge. -/
namespace Ramsey552.CycleIndex

def index (d : Nat) (i : Int) := (i % (d : Int)).toNat

theorem bounds {d : Nat} (pos : 0<d) (i : Int) : index d i<d := by
  have a := Int.emod_nonneg i (show (d:Int)≠0 by omega)
  have b := Int.emod_lt_of_pos i (show 0<(d:Int) by omega)
  unfold index;omega

theorem exact {d i : Nat} (lt : i<d) : index d (i:Int)=i := by
  unfold index
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem same {d : Nat} (pos : 0<d) (i j : Int) :
    index d i=index d j ↔ (d:Int)∣i-j := by
  have x := Int.emod_nonneg i (show (d:Int)≠0 by omega)
  have y := Int.emod_nonneg j (show (d:Int)≠0 by omega)
  unfold index
  rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero]
  omega

theorem shift {d : Nat} (pos : 0<d) (i : Int) : index d (i+d)=index d i := by
  apply (same pos _ _).mpr
  rw [show i+d-i=(d:Int) by omega]
  exact Int.dvd_refl _

theorem next {d : Nat} (pos : 0<d) (i : Int) :
    (index d i+1<d ∧ index d (i+1)=index d i+1) ∨
    (index d i+1=d ∧ index d (i+1)=0) := by
  have x := bounds pos i
  have representative := Int.emod_nonneg i (show (d:Int)≠0 by omega)
  have val : (index d i:Int)=i%(d:Int) := by unfold index;omega
  have e := (same pos (index d i) i).mp (exact x)
  have congr := (same pos (index d i+1) (i+1)).mpr (by
    rw [show (index d i : Int)+1-(i+1)=(index d i:Int)-i by omega]
    exact e)
  by_cases lt : index d i+1<d
  · left
    exact ⟨lt,congr.symm.trans (exact lt)⟩
  · right
    have border : index d i+1=d := by omega
    refine ⟨border,?_⟩
    have endEq : (index d i:Int)+1=d := by omega
    rw [←congr,endEq]
    simp [index]

theorem apart {d : Nat} (long : 3≤d) (i : Int) :
    index d (i+1)≠index d (i-1) := by
  intro equal
  have divides := (same (by omega : 0<d) _ _).mp equal
  rw [show i+1-(i-1)=2 by omega] at divides
  have := Int.le_of_dvd (by decide : (0:Int)<2) divides
  omega

#print axioms bounds
#print axioms next
#print axioms same
#print axioms apart
end Ramsey552.CycleIndex
