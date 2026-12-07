import Regular15PhysicalTraces

namespace Erdos132.RegularFifteenCoreCounts

open Quartic
open scoped Classical

noncomputable def candidateValues : Finset ℝ := candidates.toFinset.image (value theta)

private theorem constant_value (n : ℤ) : value theta (constant n)=(n:ℝ) := by simp [value,constant]
private theorem square_value (x : Quartic) : value theta (sq x)=(value theta x)^2 := by
  rw [sq,value_mul theta_quartic,pow_two]

theorem recorded_sound {x z : Quartic} {b : ℝ} (yes : recorded x z=true)
    (den : value theta z≠0) (eq : value theta x=value theta z*b) : b∈candidateValues := by
  classical
  obtain ⟨r,hr,code⟩ := List.any_eq_true.mp yes
  have exactCode := of_decide_eq_true code
  have alt := congrArg (value theta) exactCode
  rw [value_mul theta_quartic,eq] at alt
  exact Finset.mem_image.mpr ⟨r,List.mem_toFinset.mpr hr,(mul_left_cancel₀ den alt).symm⟩

/-- Two physical matches recover a candidate and its inverse in the quartic table. -/
theorem two_hits_sound {u v l m : Quartic} {b : ℝ}
    (check : twoHits u v l m=true) (den : value theta u≠value theta v)
    (nonzero : b≠0) (nonunit : b^2≠1)
    (first : 1+b^2-b*value theta u=value theta l)
    (second : 1+b^2-b*value theta v=value theta m) :
    b∈candidateValues ∧ b⁻¹∈candidateValues := by
  let x := sub l m
  let z := sub v u
  let p := add (sub (sq x) (mul u (mul x z))) (mul (sub (constant 1) l) (sq z))
  have zd : value theta z≠0 := by
    change value theta (sub v u)≠0
    rw [value_sub]
    exact sub_ne_zero.mpr (Ne.symm den)
  have ratio : value theta x=value theta z*b := by
    dsimp only [x,z]
    rw [value_sub,value_sub]
    linear_combination -first+second
  have xd : value theta x≠0 := by rw [ratio];exact mul_ne_zero zd nonzero
  have evaluation : value theta p=0 := by
    dsimp only [p]
    simp only [value_add,value_sub,square_value,value_mul theta_quartic,constant_value,Int.cast_one]
    rw [ratio,←first]
    ring
  have reversed : value theta z=value theta x*b⁻¹ := by
    rw [ratio,mul_assoc,mul_inv_cancel₀ nonzero,mul_one]
  change (decide (u=v ∨ l=m ∨ p.norm≠0 ∨ sq x=sq z) || (recorded x z && recorded z x))=true at check
  rcases Bool.or_eq_true_iff.mp check with bad|good
  · rcases of_decide_eq_true bad with eu|el|ep|es
    · exact False.elim (den (congrArg (value theta) eu))
    · have ex : value theta x=0 := by dsimp only [x];rw [value_sub,el,sub_self]
      exact False.elim (xd ex)
    · exact False.elim (value_ne_of_norm theta_quartic ep evaluation)
    · have eq := congrArg (value theta) es
      rw [square_value,square_value,ratio,mul_pow] at eq
      have e := mul_left_cancel₀ (pow_ne_zero 2 zd)
        (show (value theta z)^2*b^2=(value theta z)^2*1 by simpa using eq)
      exact False.elim (nonunit e)
  · obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨recorded_sound forward zd ratio,recorded_sound backward xd reversed⟩

/-- An internal chord shared by both polygons and one old spoke determine
the signed scale, even when no second angular match is available. -/
theorem ratio_hit_sound {x z w l : Quartic} {b : ℝ}
    (check : ratioHit x z w l=true) (z0 : value theta z≠0) (w0 : value theta w≠0)
    (nonunit : b^2≠1) (ratio : value theta x=value theta z*b^2)
    (hit : 1+b^2-b*value theta w=value theta l) : b∈candidateValues := by
  let a := sub (add x z) (mul l z)
  let d := mul z w
  let p := sub (mul (sq a) z) (mul x (sq d))
  have dz : value theta d≠0 := by
    dsimp only [d]
    rw [value_mul theta_quartic]
    exact mul_ne_zero z0 w0
  have frac : value theta a=value theta d*b := by
    dsimp only [a,d]
    rw [value_sub,value_add,value_mul theta_quartic,value_mul theta_quartic,ratio,←hit]
    ring
  have evaluation : value theta p=0 := by
    dsimp only [p]
    simp only [value_sub,value_mul theta_quartic,square_value]
    rw [frac,ratio]
    ring
  change (decide (x=z ∨ p.norm≠0) || recorded a d)=true at check
  rcases Bool.or_eq_true_iff.mp check with bad|good
  · rcases of_decide_eq_true bad with xz|nonzero
    · rw [xz] at ratio
      have same := mul_left_cancel₀ z0
        (show value theta z*b^2=value theta z*1 by simpa using ratio.symm)
      exact False.elim (nonunit same)
    · exact False.elim (value_ne_of_norm theta_quartic nonzero evaluation)
  · exact recorded_sound good dz frac

theorem all_pins (i : Fin 8) : pinsPass i.val=true := by
  fin_cases i <;> first | exact pin_0 | exact pin_1 | exact pin_2 | exact pin_3 | exact pin_4 |
    exact pin_5 | exact pin_6 | exact pin_7

theorem all_ratios (i : Fin 7) : ratiosPass i.val=true := by
  fin_cases i <;> first | exact ratio_0 | exact ratio_1 | exact ratio_2 | exact ratio_3 |
    exact ratio_4 | exact ratio_5 | exact ratio_6

theorem pin_certificate (i : Fin 8) {v l m : Quartic} (hv : v∈traces)
    (hl : l∈old) (hm : m∈old) : twoHits ((traces[i.val]?).getD (constant 0)) v l m=true := by
  have row := all_pins i
  unfold pinsPass at row
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row v hv) l hl) m hm

theorem ratio_certificate (i : Fin 7) {z w l : Quartic} (hz : z∈old)
    (hw : w∈traces) (hl : l∈old) : ratioHit ((old[i.val]?).getD (constant 0)) z w l=true := by
  have row := all_ratios i
  unfold ratiosPass at row
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row z hz) w hw) l hl

#print axioms recorded_sound
#print axioms two_hits_sound
#print axioms ratio_hit_sound
#print axioms pin_certificate
#print axioms ratio_certificate

end Erdos132.RegularFifteenCoreCounts
