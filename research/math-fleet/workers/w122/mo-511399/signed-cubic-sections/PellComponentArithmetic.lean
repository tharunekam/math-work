import PellDoubleObstruction

namespace SadowskiComponents

private theorem residues_mod_nine : ∀ a z : Fin 9,
    (z.val*z.val)%9=(33*a.val*a.val+46*a.val+17)%9 →
      (12*a.val*a.val+19*a.val+8)%9≠0 := by decide

private theorem reduce_quadratic (m a b d t : Nat) :
    (a*t*t+b*t+d)%m=(a*(t%m)*(t%m)+b*(t%m)+d)%m := by
  simp [Nat.add_mod,Nat.mul_mod]

theorem has_divisor_prime_to_six (t s : Nat) (pell : s*s=33*t*t+46*t+17) :
    let c := 12*t*t+19*t+8
    ∃ h : Nat, 1<h ∧ h∣c ∧ h%2=1 ∧ h%3≠0 := by
  let c := 12*t*t+19*t+8
  change ∃ h : Nat, 1<h ∧ h∣c ∧ h%2=1 ∧ h%3≠0
  let a : Fin 9 := ⟨t%9,by omega⟩
  let z : Fin 9 := ⟨s%9,by omega⟩
  have proj : (z.val*z.val)%9=(33*a.val*a.val+46*a.val+17)%9 := by
    change (s%9*(s%9))%9=(33*(t%9)*(t%9)+46*(t%9)+17)%9
    rw [←Nat.mul_mod,←reduce_quadratic]
    exact congrArg (fun n : Nat ↦ n%9) pell
  have n9 : c%9≠0 := by
    have r := residues_mod_nine a z proj
    change (12*t*t+19*t+8)%9≠0
    rw [reduce_quadratic]
    exact r
  have range := SadowskiDouble.parameter_mod_eight t s pell
  have n8 : c%8=4 ∨ c%8=1 := by
    change (12*t*t+19*t+8)%8=4 ∨ (12*t*t+19*t+8)%8=1
    rw [reduce_quadratic]
    rcases range with h|h <;> rw [h] <;> decide
  have big : 12<c := by dsimp [c]; omega
  rcases n8 with h|h <;> by_cases q : c%3=0
  · exact ⟨c/12,by omega,⟨12,by omega⟩,by omega,by omega⟩
  · exact ⟨c/4,by omega,⟨4,by omega⟩,by omega,by omega⟩
  · exact ⟨c/3,by omega,⟨3,by omega⟩,by omega,by omega⟩
  · exact ⟨c,by omega,Nat.dvd_refl _,by omega,q⟩

/-- A finite original integral input cannot have its translate by the root -c
also reducing to the singular point. The relation is the torsion addition law
after clearing the reduced denominator of the translated abscissa. -/
theorem translated_unit_obstruction (p b c x u v : Int)
    (pc : p∣c) (unit : ¬p∣v*((b-c)*(b-1)))
    (translate : (u+c*v)*(1+b*x)=v*((b-c)*(b-1))) : ¬p∣u := by
  rintro ⟨j,hj⟩
  obtain ⟨k,hk⟩ := pc
  apply unit
  refine ⟨(j+k*v)*(1+b*x),?_⟩
  rw [←translate,hj,hk]
  grind

#print axioms has_divisor_prime_to_six
#print axioms translated_unit_obstruction
end SadowskiComponents
