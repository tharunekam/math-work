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


private theorem remove_addend (a b q : Nat) :
    ((a+b)%q+q-b%q)%q=a%q := by
  have e := Nat.add_mod_eq_sub (a:=a) (b:=b) (c:=q)
  by_cases small : a%q+b%q<q
  · rw [if_pos small] at e
    have h : (a+b)%q+q-b%q=a%q+q := by omega
    rw [h,Nat.add_mod_right,Nat.mod_mod]
  · rw [if_neg small] at e
    have h : (a+b)%q+q-b%q=a%q := by omega
    rw [h,Nat.mod_mod]

private theorem project_mul (x k q : Nat) (d : q ∣ k) :
    (5*(x%k))%q=(5*x)%q := by
  calc
    (5*(x%k))%q = ((5%q)*((x%k)%q))%q := Nat.mul_mod _ _ _
    _ = ((5%q)*(x%q))%q := by rw [Nat.mod_mod_of_dvd _ d]
    _ = (5*x)%q := (Nat.mul_mod _ _ _).symm

/-- An integer solution of the normalized divisor equations that passes the
registered masks induces precisely the local residue tested by the kernel. -/
theorem arithmetic_possible {p x k F : Nat} (px : p+F=5*x)
    (square : k∣x*x) (base : p%278460=1)
    (passed : masks.all (fun e => e.2.testBit (p%e.1))=true) :
    possible k F (x%k)=true := by
  let d := Nat.gcd 278460 k
  have db : d∣278460 := Nat.gcd_dvd_left _ _
  have dk : d∣k := Nat.gcd_dvd_right _ _
  have pd : p%d=1%d := by rw [←Nat.mod_mod_of_dvd p db,base]
  have sq : ((x%k)*(x%k))%k=0 :=
    (Nat.mul_mod x x k).symm.trans (Nat.mod_eq_zero_of_dvd square)
  have wheel : (5*(x%k))%d=(1+F)%d := by
    rw [project_mul x k d dk,←px,Nat.add_mod p F d,Nat.add_mod 1 F d,pd]
  have tests : masks.all (fun e =>
      k%e.1 != 0 || e.2.testBit (((5*(x%k))%e.1+e.1-F%e.1)%e.1))=true := by
    apply List.all_eq_true.mpr
    intro e em
    by_cases z : k%e.1=0
    · have de : e.1∣k := Nat.dvd_of_mod_eq_zero z
      have rew : ((5*(x%k))%e.1+e.1-F%e.1)%e.1=p%e.1 := by
        rw [project_mul x k e.1 de,←px,remove_addend]
      simpa only [z,ne_eq,beq_self_eq_true,Bool.not_true,Bool.false_or,rew]
        using (List.all_eq_true.mp passed e em)
    · simp [z]
  change (decide (((x%k)*(x%k))%k=0) &&
    decide ((5*(x%k))%d=(1+F)%d) && _)=true
  simp [sq,wheel,tests]

theorem classified_of_arithmetic {p x k F u : Nat} (hk : 0<k) (hu : 0<u)
    (hf : 0<F) (small : k<110) (px : p+F=5*x) (norm : F*u=5*k+1)
    (square : k∣x*x) (base : p%278460=1)
    (passed : masks.all (fun e => e.2.testBit (p%e.1))=true) :
    k=25 ∧ (F=9 ∨ F=14) := by
  have h5 : 5∣278460 := by decide
  have mod5 : p%5=1 := by rw [←Nat.mod_mod_of_dvd p h5,base]
  have sum5 : (p+F)%5=0 := by rw [px]; omega
  have residue : F%5=4 := by omega
  have divides : F∣5*k+1 := ⟨u,norm.symm⟩
  have cap := Nat.le_mul_of_pos_right F hu
  exact short_conductors small hf residue (Nat.mod_eq_zero_of_dvd divides) (norm ▸ cap)
    (Nat.mod_lt x hk) (arithmetic_possible px square base passed)

#print axioms classified_of_arithmetic
#print axioms short_conductors
end SierpinskiShortRatios
