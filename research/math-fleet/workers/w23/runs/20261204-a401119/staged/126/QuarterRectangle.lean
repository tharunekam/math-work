import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuarterCore
import Mathlib

namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K] [CharP K 2]

def quarterFlip (a : K) (b : Bool) : K := if b then a+1 else a

omit [CharP K 2] in
theorem quarterFlip_injective (a : K) : Function.Injective (quarterFlip a) := by
  have ne : a≠a+1 := fun eq => zero_ne_one (add_left_cancel ((add_zero a).trans eq))
  intro x y eq
  cases x <;> cases y <;> first | rfl | exact False.elim (ne eq) | exact False.elim (ne eq.symm)

theorem quarterFlip_apart {u v : K} (h0 : u≠v) (h1 : u≠v+1) (a b : Bool) :
    quarterFlip u a≠quarterFlip v b := by
  cases a <;> cases b
  · exact h0
  · exact h1
  · intro h
    exact h1 (by rw [← h,CharTwo.add_cancel_right])
  · exact fun h => h0 (add_right_cancel h)

theorem quarterFlip_trace {m : ℕ} {u : K} (h : u^(2^m)=u+1) (a : Bool) :
    (quarterFlip u a)^(2^m)=quarterFlip u a+1 := by
  cases a
  · exact h
  · change (u+1)^(2^m)=u+1+1
    rw [add_pow_char_pow,one_pow,h]

theorem quarter_rectangle_value {d : ℕ} {u v p : K} (f0 : u^d=p*v)
    (f1 : (u+1)^d=p*(v+1)) (g0 : v^d=p*(u+1)) (g1 : (v+1)^d=p*u)
    (a b : Bool) :
    directionSecant d (quarterFlip u a) (quarterFlip v b)=p*(u+v)*(u+v+1) := by
  have c (r s : K) : (r+1)+(s+1)=r+s := by
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  cases a <;> cases b
  · change (u+v)*(u^d+v^d)=_
    rw [f0,g0]; ring
  · change (u+(v+1))*(u^d+(v+1)^d)=_
    rw [f0,g1]; ring
  · change ((u+1)+v)*((u+1)^d+v^d)=_
    rw [f1,g0,←mul_add,c]; ring
  · change ((u+1)+(v+1))*((u+1)^d+(v+1)^d)=_
    rw [c,f1,g1]; ring

end

theorem quarter_rectangle_eight {n m d : ℕ}
    (rest : ∀ a : GaloisField 2 n, a^(2^m)=a → a^d=a⁻¹)
    {u v p : GaloisField 2 n} (uq : u^(2^m)=u+1) (vq : v^(2^m)=v+1)
    (h0 : u≠v) (h1 : u≠v+1)
    (f0 : u^d=p*v) (f1 : (u+1)^d=p*(v+1)) (g0 : v^d=p*(u+1)) (g1 : (v+1)^d=p*u) :
    8≤OMA.S_oeis_a401119.diffUnif n d := by
  let X:Bool×Bool→GaloisField 2 n:=fun i =>
    quarterFlip u i.1/(quarterFlip u i.1+quarterFlip v i.2)
  have sep (i j : Bool×Bool) (e : X i=X j ∨ X i=X j+1) : i=j := by
    rcases direction_unordered_equal (quarterFlip_trace uq i.1) (quarterFlip_trace vq i.2)
      (quarterFlip_trace uq j.1) (quarterFlip_trace vq j.2)
      (quarterFlip_apart h0 h1 j.1 j.2) e with eq|op
    · exact Prod.ext (quarterFlip_injective u eq.1) (quarterFlip_injective v eq.2)
    · exact False.elim (quarterFlip_apart h0 h1 i.1 j.2 op.1)
  have out (i : Bool×Bool) : (X i+1)^d+(X i)^d=p*(u+v)*(u+v+1) :=
    (direction_derivative_of_restriction rest (quarterFlip_trace uq i.1)
      (quarterFlip_trace vq i.2) (quarterFlip_apart h0 h1 i.1 i.2)).trans
      (quarter_rectangle_value f0 f1 g0 g1 i.1 i.2)
  calc
    8=2*Fintype.card (Bool×Bool) := by decide
    _≤_ := twice_index_card_le_diffUnif X (p*(u+v)*(u+v+1)) sep out

end MathFleet.W23.A401119
