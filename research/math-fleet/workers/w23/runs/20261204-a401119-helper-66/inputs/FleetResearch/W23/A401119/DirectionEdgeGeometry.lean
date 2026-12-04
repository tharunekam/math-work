import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SlopeThreeCore
import Mathlib

namespace MathFleet.W23.A401119

section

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
    (hm : 2≤ m) (ht : 0< t) (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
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

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_delta_translate (d : ℕ) (u : K) :
    directionDelta d (u+1)=directionDelta d u := by
  unfold directionDelta
  rw [CharTwo.add_cancel_right,add_comm]

theorem direction_secant_partner (d : ℕ) (u : K) :
    directionSecant d u (u+1)=directionDelta d u := by
  unfold directionDelta directionSecant
  rw [←add_assoc,CharTwo.add_self_eq_zero u,zero_add,one_mul]

theorem direction_secant_translate {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) :
    directionSecant d (u+1) (v+1)=directionSecant d u v := by
  have hv : (u+1)^d+(v+1)^d=u^d+v^d := (direction_add_exchange _ _ _ _).mpr h
  have same : u+1+(v+1)=u+v := calc
    _=u+v+(1+1) := by ring
    _=u+v := by rw [CharTwo.add_self_eq_zero (1:K),add_zero]
  unfold directionSecant
  rw [same,hv]

theorem direction_secant_cross {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) :
    directionSecant d (u+1) v=directionSecant d u (v+1) := by
  have h' : directionDelta d u=directionDelta d (v+1) :=
    h.trans (direction_delta_translate d v).symm
  simpa only [CharTwo.add_cancel_right] using direction_secant_translate h'

/-- Recover both ordered directions from equality of their normalized input
points. The relative trace gives the denominator and division cancels it. -/
theorem direction_ordered_equal {m : ℕ} {u v a b : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1)
    (ha : a^(2^m)=a+1) (hb : b^(2^m)=b+1) (hne : a≠b)
    (h : u/(u+v)=a/(a+b)) : u=a ∧ v=b := by
  have tr:=direction_scaled_trace hu hv
  rw [h,direction_scaled_trace ha hb] at tr
  have hs : u+v=a+b := inv_injective tr.symm
  have hab : a+b≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  rw [hs] at h
  have h0 : u=a := by
    have he:=congrArg (fun z : K=>z*(a+b)) h
    simpa only [div_mul_cancel₀ _ hab] using he
  exact ⟨h0,add_left_cancel ((congrArg (fun z : K=>z+v) h0).symm.trans hs)⟩

theorem direction_unordered_equal {m : ℕ} {u v a b : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1)
    (ha : a^(2^m)=a+1) (hb : b^(2^m)=b+1) (hne : a≠b)
    (h : u/(u+v)=a/(a+b) ∨ u/(u+v)=a/(a+b)+1) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  rcases h with e|e
  · exact Or.inl (direction_ordered_equal hu hv ha hb hne e)
  · apply Or.inr
    rw [direction_scaled_partner hne,add_comm a b] at e
    exact direction_ordered_equal hu hv hb ha hne.symm e

end

section

/-- The six unoriented edges on four distinct directions. The first
coordinate selects one of three rows; the Boolean selects its two pairs. -/
def directionEdgeCode (r : Fin 3) (b : Bool) : Fin 4×Fin 4 :=
  if b then (![(2,3),(1,3),(1,2)] : Fin 3→Fin 4×Fin 4) r
  else (![(0,1),(0,2),(0,3)] : Fin 3→Fin 4×Fin 4) r

theorem direction_edge_code_distinct : ∀ (r : Fin 3) (b : Bool),
    (directionEdgeCode r b).1≠(directionEdgeCode r b).2 := by decide +kernel

theorem direction_edge_code_separated : ∀ (r s : Fin 3) (b c : Bool),
    (((directionEdgeCode r b).1=(directionEdgeCode s c).1 ∧
       (directionEdgeCode r b).2=(directionEdgeCode s c).2) ∨
     ((directionEdgeCode r b).1=(directionEdgeCode s c).2 ∧
       (directionEdgeCode r b).2=(directionEdgeCode s c).1)) → r=s ∧ b=c := by decide +kernel

def directionLeftID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).1)

def directionRightID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).2)

theorem direction_edge_id_separated {I : Type*} {p t : (I×Fin 3)×Bool}
    (e : (directionLeftID p=directionLeftID t ∧ directionRightID p=directionRightID t) ∨
      (directionLeftID p=directionRightID t ∧ directionRightID p=directionLeftID t)) : p=t := by
  rcases p with ⟨⟨i,r⟩,b⟩
  rcases t with ⟨⟨j,s⟩,c⟩
  have ij : i=j := by
    rcases e with h|h
    · exact congrArg Prod.fst h.1
    · exact congrArg Prod.fst h.1
  have codes : r=s ∧ b=c := by
    apply direction_edge_code_separated
    rcases e with h|h
    · exact Or.inl ⟨congrArg (fun z : I × Fin 4 => z.2) h.1,congrArg (fun z : I × Fin 4 => z.2) h.2⟩
    · exact Or.inr ⟨congrArg (fun z : I × Fin 4 => z.2) h.1,congrArg (fun z : I × Fin 4 => z.2) h.2⟩
  exact Prod.ext (Prod.ext ij codes.1) codes.2

variable {K : Type*} [Field K] [CharP K 2]

def directionVertices (u v : K) : Fin 4→K := ![u,u+1,v,v+1]

def directionRow (d : ℕ) (u v : K) : Fin 3→K :=
  ![directionDelta d u,directionSecant d u v,directionSecant d u (v+1)]

theorem direction_rectangle_outputs {d : ℕ} {u v : K} (hp : directionDelta d u=directionDelta d v)
    (r : Fin 3) (b : Bool) :
    directionSecant d (directionVertices u v (directionEdgeCode r b).1)
      (directionVertices u v (directionEdgeCode r b).2)=directionRow d u v r := by
  fin_cases r <;> cases b
  · exact direction_secant_partner d u
  · exact (direction_secant_partner d v).trans hp.symm
  · rfl
  · exact direction_secant_translate hp
  · rfl
  · exact direction_secant_cross hp

def directionRectangleInput {I : Type*} (V : I×Fin 4→K) (p : (I×Fin 3)×Bool) : K :=
  V (directionLeftID p)/(V (directionLeftID p)+V (directionRightID p))

theorem direction_rectangle_pair_separated {I : Type*} {m : ℕ} (V : I×Fin 4→K)
    (vi : Function.Injective V) (tr : ∀ j, (V j)^(2^m)=V j+1) :
    ∀ p t, directionRectangleInput V p=directionRectangleInput V t ∨
      directionRectangleInput V p=directionRectangleInput V t+1 → p=t := by
  intro p t e
  have ne : V (directionLeftID t)≠V (directionRightID t) := by
    intro eq
    exact direction_edge_code_distinct _ _ (congrArg Prod.snd (vi eq))
  have ends:=direction_unordered_equal (tr (directionLeftID p)) (tr (directionRightID p))
    (tr (directionLeftID t)) (tr (directionRightID t)) ne e
  apply direction_edge_id_separated
  rcases ends with h|h
  · exact Or.inl ⟨vi h.1,vi h.2⟩
  · exact Or.inr ⟨vi h.1,vi h.2⟩

theorem direction_rectangle_derivative {I : Type*} {m t : ℕ} (hm : 2≤ m) (ht : 0< t)
    (u v : I→K) (V : I×Fin 4→K) (hv : ∀ j, V j=directionVertices (u j.1) (v j.1) j.2)
    (vi : Function.Injective V) (tr : ∀ j, (V j)^(2^m)=V j+1)
    (hp : ∀ i, directionDelta (minusNihoExponent m t) (u i)=directionDelta (minusNihoExponent m t) (v i))
    (p : (I×Fin 3)×Bool) :
    (directionRectangleInput V p+1)^minusNihoExponent m t+(directionRectangleInput V p)^minusNihoExponent m t=
      directionRow (minusNihoExponent m t) (u p.1.1) (v p.1.1) p.1.2 := by
  have hn : V (directionLeftID p)≠V (directionRightID p) :=
    fun eq=>direction_edge_code_distinct _ _ (congrArg Prod.snd (vi eq))
  have d:=direction_scaled_derivative hm ht (tr (directionLeftID p)) (tr (directionRightID p)) hn
  unfold directionRectangleInput
  rw [d,hv (directionLeftID p),hv (directionRightID p)]
  exact direction_rectangle_outputs (hp _) _ _

end

end MathFleet.W23.A401119
