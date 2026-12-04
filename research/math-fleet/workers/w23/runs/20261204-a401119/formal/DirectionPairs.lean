import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.MinusNihoTrace
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K]

def directionDelta (d : ℕ) (u : K) : K := u^d+(u+1)^d

def directionSecant (d : ℕ) (u v : K) : K := (u+v)*(u^d+v^d)

variable [CharP K 2]

theorem direction_add_exchange (a b c e : K) :
    a+b=c+e ↔ c+a=e+b := by
  have swap (t z x y : K) (w : t+z=x+y) : x+t=y+z := by
    calc
      x+t = (x+t)+(z+z) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (x+(t+z))+z := by ring
      _ = (x+(x+y))+z := by rw [w]
      _ = (x+x)+(y+z) := by ring
      _ = y+z := by rw [CharTwo.add_self_eq_zero,zero_add]
  constructor
  · exact swap a b c e
  · intro h
    have v:=swap c a e b h
    simpa only [add_comm b a,add_comm e c] using v.symm

theorem direction_sum_fixed {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) : (u+v)^(2^m)=u+v := by
  rw [add_pow_char_pow,hu,hv]
  calc
    u+1+(v+1)=u+v+(1+1) := by ring
    _ = u+v := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem direction_scaled_partner {u v : K} (hne : u≠v) :
    u/(u+v)+1=v/(u+v) := by
  have hk : u+v≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  apply (eq_div_iff hk).mpr
  rw [add_mul,div_mul_cancel₀ _ hk,one_mul,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_scaled_trace {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) :
    (u/(u+v))^(2^m)+u/(u+v)=(u+v)⁻¹ := by
  rw [div_pow,hu,direction_sum_fixed hu hv,←add_div]
  have h : u+1+u=1 := by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [h,one_div]

theorem direction_scaled_derivative {m t : ℕ} {u v : K}
    (hm : 2≤m) (ht : 0<t) (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v)+1)^minusNihoExponent m t+(u/(u+v))^minusNihoExponent m t =
      directionSecant (minusNihoExponent m t) u v := by
  rw [direction_scaled_partner hne,div_pow,div_pow,
    minus_niho_on_subfield hm ht _ (direction_sum_fixed hu hv)]
  unfold directionSecant
  simp only [div_eq_mul_inv,inv_inv]
  ring

theorem direction_secant_fixed_iff {m d : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (directionSecant d u v)^(2^m)=directionSecant d u v ↔
      directionDelta d u=directionDelta d v := by
  have hk : u+v≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  have comm (x : K) : (x^d)^(2^m)=(x^(2^m))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold directionSecant directionDelta
  rw [mul_pow,direction_sum_fixed hu hv,add_pow_char_pow,comm u,comm v,hu,hv]
  constructor
  · intro e
    exact (direction_add_exchange _ _ _ _).mp (mul_left_cancel₀ hk e)
  · intro e
    exact congrArg (fun z=>(u+v)*z) ((direction_add_exchange _ _ _ _).mpr e)

theorem direction_delta_fixed {m d : ℕ} {u : K}
    (hu : u^(2^m)=u+1) : (directionDelta d u)^(2^m)=directionDelta d u := by
  have comm (x : K) : (x^d)^(2^m)=(x^(2^m))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold directionDelta
  rw [add_pow_char_pow,comm u,comm (u+1),trace_one_conjugate m u hu,hu,add_comm]


/-- No on-the-circle assumption on x is made: every nonfixed point in a
quadratic Frobenius orbit is recovered from two relative-trace-one directions. -/
theorem direction_recover {m : ℕ} {x : K}
    (hquad : (x^(2^m))^(2^m)=x) (hnf : x^(2^m)≠x) :
    ∃ u v : K, u^(2^m)=u+1 ∧ v^(2^m)=v+1 ∧ u≠v ∧ u/(u+v)=x := by
  let a:=x+x^(2^m)
  have ha : a≠0 := fun e=>hnf (CharTwo.add_eq_zero.mp e).symm
  have haf : a^(2^m)=a := by
    dsimp [a]
    rw [add_pow_char_pow,hquad,add_comm]
  let u:=x/a
  have hxu : x^(2^m)=x+a := by
    dsimp [a]
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hu : u^(2^m)=u+1 := by
    calc
      u^(2^m)=x^(2^m)/a := by rw [show u=x/a from rfl,div_pow,haf]
      _ = (x+a)/a := congrArg (fun z=>z/a) hxu
      _ = u+1 := by rw [add_div,div_self ha]
  let v:=u+a⁻¹
  have hv : v^(2^m)=v+1 := by
    dsimp only [v]
    rw [add_pow_char_pow,hu,inv_pow,haf,add_right_comm]
  have hs : u+v=a⁻¹ := by
    dsimp only [v]
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hne : u≠v := by
    intro h
    have hz : (0:K)=a⁻¹ := by simpa only [←h,CharTwo.add_self_eq_zero] using hs
    exact (inv_ne_zero ha) hz.symm
  refine ⟨u,v,hu,hv,hne,?_⟩
  rw [hs,show u=x/a from rfl]
  simp only [div_eq_mul_inv,inv_inv]
  rw [mul_assoc,inv_mul_cancel₀ ha,mul_one]

end MathFleet.W23.A401119
