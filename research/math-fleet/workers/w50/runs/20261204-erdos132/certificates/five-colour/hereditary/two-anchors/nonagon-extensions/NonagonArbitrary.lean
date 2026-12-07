import NonagonCharts
import NonagonRotationCore

namespace Erdos132.NonagonCharts
open NonagonCandidateGraph NonagonEvaluation

/-- Any three distinct sites with known old distances place the observer in
the displayed 37-element cyclotomic set. Multiplication by an old vertex
normalizes the first anchor and is an isometry of the plane. -/
theorem arbitrary {z : ℂ} (hz : IsPrimitiveRoot z 9) (x : ℂ)
    (a b c : Fin 9) (ab : a≠b) (ac : a≠c) (bc : b≠c) (i j k : Fin 4)
    (ha : (dist x (z^a.val):ℂ)^2=value z (label i))
    (hb : (dist x (z^b.val):ℂ)^2=value z (label j))
    (hc : (dist x (z^c.val):ℂ)^2=value z (label k)) :
    ∃v∈vertices++candidates.toList,value z v=x := by
  classical
  let y:=x/z^a.val
  have unit : ‖z^a.val‖=1 := by rw [norm_pow,hz.norm'_eq_one (by decide),one_pow]
  have nz : z^a.val≠0 := by intro eq;rw [eq,norm_zero] at unit;norm_num at unit
  have restore : z^a.val*y=x := by dsimp only [y];field_simp [nz]
  have scaled (l : Fin 9) : dist y (z^(shift a l).val)=dist x (z^l.val) := by
    have algebra : z^a.val*z^(shift a l).val=z^l.val := by
      simpa only [mul_value hz,root_value hz] using congrArg (value z) (shift_mul a l)
    calc
      dist y (z^(shift a l).val)=‖z^a.val‖*‖y-z^(shift a l).val‖ := by rw [unit,one_mul,Complex.dist_eq]
      _=‖x-z^l.val‖ := by rw [←norm_mul,mul_sub,restore,algebra]
      _=dist x (z^l.val) := (Complex.dist_eq _ _).symm
  have first : (dist y 1:ℂ)^2=value z (label i) := by
    have e:=scaled a
    rw [shift_self] at e
    simp only [Fin.val_zero,pow_zero] at e
    rw [e,ha]
  have second : (dist y (z^(shift a b).val):ℂ)^2=value z (label j) := by rw [scaled,hb]
  have third : (dist y (z^(shift a c).val):ℂ)^2=value z (label k) := by rw [scaled,hc]
  have neB : shift a b≠0 := by
    intro e
    exact ab (shift_injective a a b ((shift_self a).trans e.symm))
  have neC : shift a c≠0 := by
    intro e
    exact ac (shift_injective a a c ((shift_self a).trans e.symm))
  have neBC : shift a b≠shift a c := fun e=>bc (shift_injective a b c e)
  have result : ∃v∈vertices++candidates.toList,value z v=y := by
    rcases lt_or_gt_of_ne neBC with less|more
    · exact normalized hz y _ _ (Fin.pos_iff_ne_zero.mpr neB) less i j k first second third
    · exact normalized hz y _ _ (Fin.pos_iff_ne_zero.mpr neC) more i k j first third second
  obtain ⟨v,mem,eq⟩:=result
  have all:=List.all_eq_true.mp (rotate_all a) v mem
  refine ⟨mul (root a) v,List.contains_iff_mem.mp all,?_⟩
  rw [mul_value hz,root_value hz,eq,restore]

end Erdos132.NonagonCharts
#print axioms Erdos132.NonagonCharts.arbitrary
