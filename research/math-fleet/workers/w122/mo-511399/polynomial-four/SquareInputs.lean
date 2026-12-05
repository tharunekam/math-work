import Arithmetic
import Tight
namespace SixInputs.PolynomialFour

theorem integer_root (m n:Nat) (hm:0<m) (B:Int)
    (h:(n:Int)^2=(m:Int)^2*B) : ∃ y:Int, B=y^2 := by
  have mp : 0 < (m:Int) := by omega
  have nn := Int.mul_nonneg (show 0≤(n:Int) by omega) (show 0≤(n:Int) by omega)
  have nonneg : 0≤B := by
    apply Classical.byContradiction
    intro neg
    have e:=Int.mul_pos (Int.mul_pos mp mp) (show 0< -B by omega)
    grind
  have eb : (B.toNat:Int)=B := Int.toNat_of_nonneg nonneg
  have hnat : n^2=m^2*B.toNat := by
    apply Int.ofNat_inj.mp
    simpa [eb] using h
  obtain ⟨r,hr⟩:=SixInputs.PositiveDoubles.cancel_square n m B.toNat hm hnat
  refine ⟨(r:Int),?_⟩
  have hh:=congrArg (fun t:Nat => (t:Int)) hr
  simpa [eb] using hh.symm

theorem sad_square_input (k x:Int) (m n:Nat) (hx:3≤x) (hm:1+x=(m:Int)^2)
    (hn:(1+x)*sad x (k^2)=(n:Int)^2) : k^2<2*x := by
  have mp : 0<m := by
    by_cases eq:m=0
    · subst m; simp at hm; omega
    · omega
  rw [hm] at hn
  obtain ⟨y,h⟩:=integer_root m n mp _ hn.symm
  exact sad_bound x k y hx h

theorem and_square_input (k x:Int) (m n:Nat) (hx:3≤x) (hm:1+x=(m:Int)^2)
    (hn:(1+x)*andr x (k^2)=(n:Int)^2) : k^2<3*x := by
  have mp : 0<m := by
    by_cases eq:m=0
    · subst m; simp at hm; omega
    · omega
  rw [hm] at hn
  obtain ⟨y,h⟩:=integer_root m n mp _ hn.symm
  exact and_bound x k y hx h

#print axioms sad_square_input
#print axioms and_square_input
end SixInputs.PolynomialFour
