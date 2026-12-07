import NonagonEvaluation

namespace Erdos132.NonagonCharts
open NonagonCandidateGraph NonagonEvaluation ComplexConjugate

deriving instance LawfulBEq for Z9

private theorem distance_product (x y : ℂ) :
    (x-y)*(conj x-conj y)=(dist x y:ℂ)^2 := by
  rw [←map_sub,Complex.dist_eq]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (x-y)

/-- Three old squared distances solve for both coordinates by the two-by-two
determinant. The absolute distance at 1 is retained; merely solving the
difference equations would admit extraneous charts. -/
theorem normalized {z : ℂ} (hz : IsPrimitiveRoot z 9) (x : ℂ)
    (b c : Fin 9) (hb : 0<b) (bc : b<c) (i j k : Fin 4)
    (h0 : (dist x 1:ℂ)^2=value z (label i))
    (h1 : (dist x (z^b.val):ℂ)^2=value z (label j))
    (h2 : (dist x (z^c.val):ℂ)^2=value z (label k)) :
    ∃w∈vertices++candidates.toList,value z w=x := by
  classical
  let q:=solve b c i j k
  let y:=z^b.val
  let w:=z^c.val
  let A:=1-conj y
  let B:=1-y
  let C:=1-conj w
  let E:=1-w
  let L:=value z (label j)-value z (label i)
  let M:=value z (label k)-value z (label i)
  have yunit : y*conj y=1 := by
    have n : ‖y‖=1 := by dsimp only [y];rw [norm_pow,hz.norm'_eq_one (by decide),one_pow]
    rw [Complex.mul_conj',n];norm_num
  have wunit : w*conj w=1 := by
    have n : ‖w‖=1 := by dsimp only [w];rw [norm_pow,hz.norm'_eq_one (by decide),one_pow]
    rw [Complex.mul_conj',n];norm_num
  have e0 : (x-1)*(conj x-1)=value z (label i) := by
    simpa only [map_one] using (distance_product x 1).trans h0
  have ey : (x-y)*(conj x-conj y)=value z (label j):=(distance_product x y).trans h1
  have ew : (x-w)*(conj x-conj w)=value z (label k):=(distance_product x w).trans h2
  have first : A*x+B*conj x=L := by
    dsimp only [A,B,L]
    linear_combination ey-e0-yunit
  have second : C*x+E*conj x=M := by
    dsimp only [C,E,M]
    linear_combination ew-e0-wunit
  have den : value z q.den=A*E-B*C := by
    simp only [q,solve,sub_value,mul_value hz,conj_value hz,root_value hz,one_value,A,B,C,E,y,w]
  have left : value z q.left=L*E-M*B := by
    simp only [q,solve,sub_value,mul_value hz,root_value hz,one_value,L,M,B,E,y,w]
  have right : value z q.right=A*M-C*L := by
    simp only [q,solve,sub_value,mul_value hz,conj_value hz,root_value hz,one_value,A,C,M,L,y,w]
  have old : q.old=label i := rfl
  have p : value z q.den*x=value z q.left := by rw [den,left];linear_combination E*first-B*second
  have r : value z q.den*conj x=value z q.right := by rw [den,right];linear_combination A*second-C*first
  have chk:=NonagonCandidateGraph.charts_cover b c hb bc i j k
  change ((q.den!=zero) && (!consistent q || (vertices++candidates.toList).any (represents q)))=true at chk
  obtain ⟨notZero,alternatives⟩:=Bool.and_eq_true_iff.mp chk
  have dn : value z q.den≠0 := by
    intro eq
    have gap : q.den=zero := injective hz (eq.trans (zero_value z).symm)
    simp [gap] at notZero
  have ringEq : mul (sub q.left q.den) (sub q.right q.den)=mul q.old (mul q.den q.den) := by
    apply injective hz
    simp only [mul_value hz,sub_value,old,←p,←r]
    linear_combination (value z q.den)^2*e0
  have checks : consistent q=true := by simp [consistent,ringEq]
  have some : (vertices++candidates.toList).any (represents q)=true := by simpa [checks] using alternatives
  obtain ⟨v,mem,repr⟩:=List.any_eq_true.mp some
  have pl : q.left=mul q.den v := by
    have first : (q.left==mul q.den v)=true := (Bool.and_eq_true_iff.mp repr).1
    exact eq_of_beq first
  refine ⟨v,mem,mul_left_cancel₀ dn ?_⟩
  rw [←mul_value hz,←pl,p]

end Erdos132.NonagonCharts
#print axioms Erdos132.NonagonCharts.normalized
