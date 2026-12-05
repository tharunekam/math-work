import FirstZeroMeaning

/-! The adjacent-red lower bound of thirteen is sharp, already with a blue final position. -/
namespace Green17FirstZero

def witnessSites : List Nat := [0,1,16,33,38,55,62,71,84,88,93,107,122]
def sharpColor (n : Nat) : Bool := witnessSites.contains n

theorem sharp_population : population sharpColor 139=13 := by decide +kernel
theorem sharp_ends : sharpColor 0=true ∧ sharpColor 1=true ∧ sharpColor 138=false := by decide +kernel

private def finiteGood (m : Nat) (p : Bool) : Bool :=
  (List.range (138/m)).all fun q =>
    (List.range (139-m*(q+1))).all fun a =>
      (List.range (m+1)).any fun j => sharpColor (a+j*(q+1))!=p

set_option maxHeartbeats 0 in
private theorem physical : finiteGood 2 true=true ∧ finiteGood 16 false=true := by decide +kernel

private theorem from_physical (m : Nat) (mp : 0<m) (p : Bool) (ok : finiteGood m p=true) :
    Free sharpColor m p := by
  intro a d dp fit mono
  have times : m*d≤138 := by omega
  have dmax : d≤138/m := (Nat.le_div_iff_mul_le mp).mpr (by simpa [Nat.mul_comm] using times)
  have dd : d-1+1=d := by omega
  have atD := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
  have atA := List.all_eq_true.mp atD a (List.mem_range.mpr (by rw [dd];omega))
  obtain ⟨j,jb,different⟩:=List.any_eq_true.mp atA
  have good := mono ⟨j,List.mem_range.mp jb⟩
  simp [dd,good] at different

theorem sharp_free : Free sharpColor 2 true ∧ Free sharpColor 16 false :=
  ⟨from_physical 2 (by decide) true physical.1,from_physical 16 (by decide) false physical.2⟩

#print axioms sharp_population
#print axioms sharp_free
end Green17FirstZero
