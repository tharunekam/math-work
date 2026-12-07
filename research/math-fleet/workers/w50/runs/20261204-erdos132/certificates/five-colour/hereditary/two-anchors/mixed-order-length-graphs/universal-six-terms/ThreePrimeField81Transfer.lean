import ThreePrimeField81Chart

namespace Erdos132.ThreePrimeBalance
variable {K : Type*} [Field K]

/-- One geometric contact at a normalized pin. The finite candidate exponents come from
the mirror-or-exception conclusion. The remaining disjuncts are actual field equalities. -/
def fieldArm (x : K) (b c : Nat) : Prop :=
  ∃ q ∈ options b ++ options c, q ≠ 0 ∧
    (purePair b q = true ∨ 1-(2+x)^q = (2+x)^b) ∧
    (purePair c q = true ∨ 1-(2+x)^q = (2+x)^c)

private theorem optionBounds :
    (List.range 80).all (fun b => (options b).all (fun q => decide (q<80))) = true := by
  decide +kernel

private theorem differenceBounds :
    (List.range 80).all (fun q => q==0 || decide (residueLog q<80)) = true := by
  decide +kernel

private theorem bounded_option {b q : Nat} (hb : b<80) (hq : q ∈ options b) : q<80 := by
  have h := List.all_eq_true.mp optionBounds b (List.mem_range.mpr hb)
  simpa using List.all_eq_true.mp h q hq

private theorem bounded_difference {q : Nat} (hq : q<80) (nonzero : q≠0) : residueLog q<80 := by
  have h := List.all_eq_true.mp differenceBounds q (List.mem_range.mpr hq)
  simpa [nonzero] using h

theorem field_to_exponent (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0)
    (different : x≠1) {b q : Nat} (hb : b<80) (hq : q<80) (nz : q≠0)
    (eqn : 1-(2+x)^q = (2+x)^b) : residueLog q=b := by
  have hr := bounded_difference hq nz
  have eqv := actual_subtract_from_one x three (⟨q,hq⟩ : Fin 80)
  change 1-value x q = value x (residueLog q) at eqv
  rw [← actual_powers x three fifth q hq, ← actual_powers x three fifth (residueLog q) hr] at eqv
  have eqp : (2+x)^(residueLog q)=(2+x)^b := eqv.symm.trans eqn
  have ord := actual_order x three fifth different
  have fin : IsOfFinOrder (2+x) := orderOf_ne_zero_iff.mp (by rw [ord]; decide)
  have eqm := fin.pow_eq_pow_iff_modEq.mp eqp
  rw [ord] at eqm
  change residueLog q % 80 = b % 80 at eqm
  simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hb] using eqm

theorem field_arm_sound (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0)
    (different : x≠1) {b c : Nat} (hb : b<80) (hc : c<80)
    (admitted : fieldArm x b c) : arm b c = true := by
  rcases admitted with ⟨q,hq,nonzero,leftArm,rightArm⟩
  have bound : q<80 := by
    rcases List.mem_append.mp hq with a | a
    · exact bounded_option hb a
    · exact bounded_option hc a
  have left : purePair b q = true ∨ residueLog q=b :=
    leftArm.imp id (field_to_exponent x three fifth different hb bound nonzero)
  have right : purePair c q = true ∨ residueLog q=c :=
    rightArm.imp id (field_to_exponent x three fifth different hc bound nonzero)
  unfold arm
  apply List.any_eq_true.mpr
  refine ⟨q,hq,?_⟩
  rcases left with a|a <;> rcases right with b|b <;> simp [nonzero,a,b]

/-- No three actual field contacts exist after the mirror-or-exception arithmetic
normalization. The residue degree of the larger characteristic-three field is unrestricted. -/
theorem no_actual_three_contacts (x : K) (three : (3:K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (different : x≠1) (b c : Fin 80)
    (b0 : b.val≠0) (c0 : c.val≠0) (bc : b.val≠c.val)
    (h₁ : fieldArm x b.val c.val)
    (h₂ : fieldArm x (relative 0 b.val) (relative c.val b.val))
    (h₃ : fieldArm x (relative 0 c.val) (relative b.val c.val)) : False := by
  have bound (i j : Nat) : relative i j<80 := Nat.mod_lt _ (by decide)
  have arm₁ := field_arm_sound x three fifth different b.isLt c.isLt h₁
  have arm₂ := field_arm_sound x three fifth different (bound _ _) (bound _ _) h₂
  have arm₃ := field_arm_sound x three fifth different (bound _ _) (bound _ _) h₃
  have yes : triple b.val c.val = true := by simp [triple,b0,c0,bc,arm₁,arm₂,arm₃]
  have none := no_three_continuations
  change (List.range 80).all (fun i => (List.range 80).all (fun j => !(triple i j))) = true at none
  have row := List.all_eq_true.mp none b.val (List.mem_range.mpr b.isLt)
  have no := List.all_eq_true.mp row c.val (List.mem_range.mpr c.isLt)
  simp [yes] at no

#print axioms field_to_exponent
#print axioms field_arm_sound
#print axioms no_actual_three_contacts
end Erdos132.ThreePrimeBalance
