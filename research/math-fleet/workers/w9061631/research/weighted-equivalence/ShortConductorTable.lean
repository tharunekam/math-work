import Init

/-! A kernel-verifiable table for the short middle-denominator parameter
in the 25-mask Sierpinski problem. The table concerns residues and natural
divisors. Its use assumes no conjecture about the distribution of primes. -/
namespace SierpinskiShortRatios

def masks : List (Nat × Nat) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

def possible (k F r : Nat) : Bool :=
  decide (r*r%k=0) &&
    decide ((5*r)%(Nat.gcd 278460 k)=(1+F)%(Nat.gcd 278460 k)) &&
    masks.all fun entry =>
      k%entry.1 != 0 || entry.2.testBit (((5*r)%entry.1+entry.1-F%entry.1)%entry.1)

def checkOffset (k F : Nat) : Bool :=
  if 0<F ∧ F%5=4 ∧ (5*k+1)%F=0 then
    if k=25 ∧ (F=9 ∨ F=14) then true else !((List.range k).any (possible k F))
  else true

def checkedBlock (j : Nat) : Bool :=
  (List.range 10).all fun i =>
    let k := j*10+i
    (List.range (5*k+2)).all (checkOffset k)

set_option maxRecDepth 150000
set_option maxHeartbeats 100000000
private theorem block0 : checkedBlock 0 = true := by decide +kernel
private theorem block1 : checkedBlock 1 = true := by decide +kernel
private theorem block2 : checkedBlock 2 = true := by decide +kernel
private theorem block3 : checkedBlock 3 = true := by decide +kernel
private theorem block4 : checkedBlock 4 = true := by decide +kernel
private theorem block5 : checkedBlock 5 = true := by decide +kernel
private theorem block6 : checkedBlock 6 = true := by decide +kernel
private theorem block7 : checkedBlock 7 = true := by decide +kernel
private theorem block8 : checkedBlock 8 = true := by decide +kernel
private theorem block9 : checkedBlock 9 = true := by decide +kernel
private theorem block10 : checkedBlock 10 = true := by decide +kernel

private theorem checked (j : Nat) (h : j<11) : checkedBlock j=true := by
  have cells : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases cells with e|e|e|e|e|e|e|e|e|e|e <;> subst j <;>
    first | exact block0 | exact block1 | exact block2 | exact block3 | exact block4 | exact block5 | exact block6 | exact block7 | exact block8 | exact block9 | exact block10

/-- Every possible local configuration of conductor below 110 has conductor
25 and offset 9 or 14. -/
theorem short_conductors {k F r : Nat} (small : k<110) (offset : 0<F)
    (residue : F%5=4) (divisor : (5*k+1)%F=0) (bound : F≤5*k+1)
    (ri : r<k) (hit : possible k F r=true) : k=25 ∧ (F=9 ∨ F=14) := by
  have part : (List.range 10).all (fun i =>
      (List.range (5*(k/10*10+i)+2)).all (checkOffset (k/10*10+i)))=true :=
    checked (k/10) (by omega)
  have krow := List.all_eq_true.mp part (k%10) (List.mem_range.mpr (by omega))
  have rebuild : k/10*10+k%10=k := by omega
  rw [rebuild] at krow
  have gate := List.all_eq_true.mp krow F (List.mem_range.mpr (by omega))
  have someHit : (List.range k).any (possible k F)=true :=
    List.any_eq_true.mpr ⟨r,List.mem_range.mpr ri,hit⟩
  by_cases ok : k=25 ∧ (F=9 ∨ F=14)
  · exact ok
  · simp [checkOffset,offset,residue,divisor,ok,someHit] at gate

#print axioms short_conductors
end SierpinskiShortRatios
