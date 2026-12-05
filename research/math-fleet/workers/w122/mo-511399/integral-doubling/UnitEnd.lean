import Arithmetic
import Force
namespace SixInputs.PositiveDoubles

theorem finish_unit (b c u v : Nat) (hb : 1<b) (hc : b<c) (hv : 0<v)
    (hu : u=4*v+1) (hm : b<5*u)
    (hq : coeff₂ (b:Int) u*(c:Int)^2 + coeff₁ b u*c + coeff₀ b = 0) :
    b=4*v+4 ∧ c=(4*v+3)^2 := by
  let d : Nat := 4*(u+1)*(b*u+1)
  let m : Nat := b*(v+1)*(b*v+1)
  let e : Int := 2*coeff₂ (b:Int) u*c+coeff₁ b u
  have hu' : (u:Int)=4*(v:Int)+1 := by omega
  have discr := square_discriminant (b:Int) c u v hu' hq
  have esq : e^2 = ((d^2*m : Nat):Int) := by simpa [e,d,m] using discr
  have abs' : e.natAbs^2=d^2*m := by
    calc
      e.natAbs^2=(e^2).natAbs := by rw [Int.natAbs_pow]
      _ = (((d^2*m : Nat):Int)).natAbs := congrArg Int.natAbs esq
      _ = d^2*m := rfl
  have dpos : 0<d := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  obtain ⟨y,hy⟩ := cancel_square e.natAbs d m dpos abs'
  have ys : (y:Int)^2=(b:Int)*((v:Int)+1)*((b:Int)*v+1) := by
    have q := congrArg Int.ofNat hy
    simpa [m] using q
  have bv := force_b (b:Int) v y (by omega) (by omega) (by omega) (by omega) ys
  have eqb : (b:Int)=(u:Int)+3 := by omega
  rw [eqb,final_factors] at hq
  have u1 : 0<(u:Int) := by omega
  have c1 : 1<(c:Int) := by omega
  have u2 := Int.mul_pos u1 u1
  have u3 := Int.mul_pos u2 u1
  have p : 1 < (u:Int)^3+4*(u:Int)^2+3*(u:Int)+1 := by grind
  have pp := Int.mul_lt_mul_of_pos_right p (by omega : 0<(c:Int))
  have nzero : (c:Int)*((u:Int)^3+4*(u:Int)^2+3*(u:Int)+1)-1≠0 := by grind
  have part : ((u:Int)+2)^2-(c:Int)=0 := by
    apply Int.eq_of_mul_eq_mul_right nzero
    simpa using hq
  have res : (c:Int)=(4*(v:Int)+3)^2 := by grind
  exact ⟨by omega, by exact Int.ofNat_inj.mp (by simpa using res)⟩

#print axioms finish_unit
end SixInputs.PositiveDoubles
