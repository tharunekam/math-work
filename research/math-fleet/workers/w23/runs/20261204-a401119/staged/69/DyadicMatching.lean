import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DyadicFieldArithmetic
import FleetResearch.W23.A401119.DyadicNormalizedPairs
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

end

section

variable {K : Type*} [Field K]

def directionNorm (u : K) : K := u*(u+1)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem exists_direction_of_trace_coordinate {m : ℕ} (hm : 0< m)
    (z : ↥(directionTraceSet m)) :
    ∃ u : GaloisField 2 (m+m), u^(2^m)=u+1 ∧ directionNorm u=z.val := by
  obtain ⟨fixed,trace⟩:=z.property
  have h0:=asTraceSum_double_of_fixed fixed
  obtain ⟨u,hu⟩:=(galoisField_artinSchreier_iff (n:=m+m) (by omega) z.val).mpr h0
  have he : u^(2^m)+u=1 := by rw [←asTraceSum_artinSchreier,hu,trace]
  have hq : u^(2^m)=u+1 := calc
    _=(u^(2^m)+u)+u := by rw [add_assoc,CharTwo.add_self_eq_zero u,add_zero]
    _=u+1 := by
      rw [he]
      exact add_comm (1 : GaloisField 2 (m+m)) u
  exact ⟨u,hq,(show directionNorm u=u^2+u by unfold directionNorm;ring).trans hu⟩

end

section



noncomputable def directionChoice {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    GaloisField 2 (m+m) := Classical.choose (exists_direction_of_trace_coordinate hm z)

theorem directionChoice_spec {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    (directionChoice hm z)^(2^m)=directionChoice hm z+1 ∧ directionNorm (directionChoice hm z)=z.val :=
  Classical.choose_spec (exists_direction_of_trace_coordinate hm z)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem trace_one_conjugate (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    (x+1)^(2^m)=x := by
  rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]

theorem direction_norm_fixed {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    (directionNorm u)^(2^m)=directionNorm u := by
  unfold directionNorm
  rw [mul_pow,trace_one_conjugate m u hu,hu,mul_comm]

theorem direction_norm_trace {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    asTraceSum m (directionNorm u)=1 := by
  have he : directionNorm u=u^2+u := by unfold directionNorm;ring
  rw [he,asTraceSum_artinSchreier,hu,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

end

section



noncomputable def directionPoint {m : ℕ} (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    ↥(directionTraceSet m) := ⟨directionNorm u,direction_norm_fixed hu,direction_norm_trace hu⟩

end

section

variable {K : Type*} [Field K]

def directionDelta (d : ℕ) (u : K) : K := u^d+(u+1)^d

def directionSigma (d : ℕ) (u : K) : K := u^d/directionDelta d u

end

section



theorem direction_out_nonzero_of_injective {K : Type*} [Field K] [CharP K 2]
    {d : ℕ} (inj : Function.Injective (fun x : K=>x^d)) (x : K) :
    (x+1)^d+x^d≠0 := by
  intro h
  have e : x+1=x := inj (CharTwo.add_eq_zero.mp h)
  exact one_ne_zero (add_left_cancel (show x+1=x+0 by rw [add_zero];exact e))

theorem direction_delta_ne_zero {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) (u : K) : directionDelta d u≠0 := by
  intro h
  exact direction_out_nonzero_of_injective inj u ((add_comm _ _).trans h)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_delta_fixed {m d : ℕ} {u : K}
    (hu : u^(2^m)=u+1) : (directionDelta d u)^(2^m)=directionDelta d u := by
  have comm (x : K) : (x^d)^(2^m)=(x^(2^m))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold directionDelta
  rw [add_pow_char_pow,comm u,comm (u+1),trace_one_conjugate m u hu,hu,add_comm]

theorem direction_sigma_plus_one {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d u+1=(u+1)^d/directionDelta d u := by
  unfold directionSigma
  apply (eq_div_iff hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn,one_mul,directionDelta,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_sigma_trace_one {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) : (directionSigma d u)^(2^m)=directionSigma d u+1 := by
  have hc : (u^d)^(2^m)=(u^(2^m))^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [direction_sigma_plus_one _ hn,directionSigma,div_pow,hc,hu,direction_delta_fixed hu]

end

section



noncomputable def directionAction {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d)) (z : ↥(directionTraceSet m)) :
    ↥(directionTraceSet m) :=
  directionPoint (directionSigma d (directionChoice hm z))
    (direction_sigma_trace_one (directionChoice_spec hm z).1 (direction_delta_ne_zero inj _))

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_quadratic_same_pair {x y : K} (h : x^2+x=y^2+y) :
    x=y ∨ x=y+1 := by
  have hp : (x+y)*(x+y+1)=0 := calc
    (x+y)*(x+y+1) = ((x^2+x)+(y^2+y))+(x*y+x*y) := by ring
    _ = 0 := by rw [h,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
  rcases mul_eq_zero.mp hp with e|e
  · exact Or.inl (CharTwo.add_eq_zero.mp e)
  · rw [add_assoc] at e
    exact Or.inr (CharTwo.add_eq_zero.mp e)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_norm_pair_iff {u v : K} :
    directionNorm u=directionNorm v ↔ u=v ∨ u=v+1 := by
  constructor
  · intro h
    apply as_quadratic_same_pair
    have eq (z : K) : z^2+z=directionNorm z := by unfold directionNorm;ring
    rw [eq,eq,h]
  · rintro (rfl|rfl)
    · rfl
    · unfold directionNorm
      rw [CharTwo.add_cancel_right,mul_comm]

end

section



theorem direction_norm_translate {K : Type*} [Field K] [CharP K 2] (u : K) :
    directionNorm (u+1)=directionNorm u := by
  unfold directionNorm
  rw [CharTwo.add_cancel_right,mul_comm]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_delta_translate (d : ℕ) (u : K) :
    directionDelta d (u+1)=directionDelta d u := by
  unfold directionDelta
  rw [CharTwo.add_cancel_right,add_comm]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_sigma_translate {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d (u+1)=directionSigma d u+1 := by
  rw [direction_sigma_plus_one _ hn,directionSigma,direction_delta_translate]

end

section



theorem direction_norm_sigma_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) {u v : K} (h : directionNorm u=directionNorm v) :
    directionNorm (directionSigma d u)=directionNorm (directionSigma d v) := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_sigma_translate _ (direction_delta_ne_zero inj _),direction_norm_translate]

theorem directionAction_at {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    directionAction hm inj (directionPoint u hu)=directionPoint (directionSigma d u)
      (direction_sigma_trace_one hu (direction_delta_ne_zero inj _)) := by
  apply Subtype.ext
  exact direction_norm_sigma_respects_pair inj (directionChoice_spec hm (directionPoint u hu)).2

theorem direction_double_sum {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (square : (∀ x : K, (x^d)^d=x) ∨ (∀ x : K, (x^d)^d=x^(2^m)))
    {u : K} (hu : u^(2^m)=u+1) : (u^d)^d+((u+1)^d)^d=1 := by
  rcases square with hid|hfrob
  · rw [hid,hid,←add_assoc,CharTwo.add_self_eq_zero u,zero_add]
  · rw [hfrob,hfrob,trace_one_conjugate m u hu,hu,add_right_comm,CharTwo.add_self_eq_zero u,zero_add]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_sigma_delta_of_double {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹)
    (double : (u^d)^d+((u+1)^d)^d=1) :
    directionDelta d (directionSigma d u)=directionDelta d u := by
  let p:=directionDelta d u
  have pf : p^(2^m)=p := direction_delta_fixed hu
  have rest : p^d=p⁻¹ := invOnBase p pf
  rw [directionDelta,direction_sigma_plus_one _ hn]
  change (u^d/p)^d+((u+1)^d/p)^d=p
  rw [div_pow,div_pow,rest,←add_div,double,one_div,inv_inv]

theorem direction_sigma_square_of_double {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹)
    (double : (u^d)^d+((u+1)^d)^d=1) :
    directionSigma d (directionSigma d u)=(u^d)^d := by
  let p:=directionDelta d u
  have pd : p^d=p⁻¹ := invOnBase _ (direction_delta_fixed hu)
  have parent:=direction_sigma_delta_of_double hu hn invOnBase double
  change (u^d/p)^d/directionDelta d (directionSigma d u)=(u^d)^d
  rw [parent,div_pow,pd]
  change ((u^d)^d/p⁻¹)/p=(u^d)^d
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_inv,mul_assoc,mul_inv_cancel₀ hn,mul_one]

end

section



theorem directionAction_involutive {m d : ℕ} (hm : 0< m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m))) :
    Function.Involutive (directionAction hm inj) := by
  intro z
  let u:=directionChoice hm z
  have hu : u^(2^m)=u+1 := (directionChoice_spec hm z).1
  have hz : directionPoint u hu=z := Subtype.ext (directionChoice_spec hm z).2
  have hσ:=direction_sigma_trace_one hu (direction_delta_ne_zero inj u)
  have hdouble:=direction_sigma_square_of_double hu (direction_delta_ne_zero inj u) rest
    (direction_double_sum square hu)
  calc
    directionAction hm inj (directionAction hm inj z) =
      directionAction hm inj (directionPoint (directionSigma d u) hσ) := rfl
    _=directionPoint (directionSigma d (directionSigma d u))
        (direction_sigma_trace_one hσ (direction_delta_ne_zero inj _)) :=
      directionAction_at hm inj _ hσ
    _=directionPoint u hu := by
      apply Subtype.ext
      change directionNorm (directionSigma d (directionSigma d u))=directionNorm u
      rw [hdouble]
      rcases square with a|b
      · rw [a]
      · rw [b,hu,direction_norm_translate]
    _=z := hz

theorem direction_delta_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    {u v : K} (h : directionNorm u=directionNorm v) : directionDelta d u=directionDelta d v := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_delta_translate]

def directionEdgeCode (r : Fin 3) (b : Bool) : Fin 4×Fin 4 :=
  if b then (![(2,3),(1,3),(1,2)] : Fin 3→Fin 4×Fin 4) r
  else (![(0,1),(0,2),(0,3)] : Fin 3→Fin 4×Fin 4) r

def directionLeftID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).1)

def directionRightID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).2)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionRectangleInput {I : Type*} (V : I×Fin 4→K) (p : (I×Fin 3)×Bool) : K :=
  V (directionLeftID p)/(V (directionLeftID p)+V (directionRightID p))

end

section

variable {K : Type*} [Field K]

def directionSecant (d : ℕ) (u v : K) : K := (u+v)*(u^d+v^d)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionRow (d : ℕ) (u v : K) : Fin 3→K :=
  ![directionDelta d u,directionSecant d u v,directionSecant d u (v+1)]

end

section



def directionSideIndex : Fin 4→Bool := ![false,false,true,true]

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionVertices (u v : K) : Fin 4→K := ![u,u+1,v,v+1]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_scaled_partner {u v : K} (hne : u≠v) :
    u/(u+v)+1=v/(u+v) := by
  have hk : u+v≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  apply (eq_div_iff hk).mpr
  rw [add_mul,div_mul_cancel₀ _ hk,one_mul,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_sum_fixed {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) : (u+v)^(2^m)=u+v := by
  rw [add_pow_char_pow,hu,hv]
  calc
    u+1+(v+1)=u+v+(1+1) := by ring
    _ = u+v := by rw [CharTwo.add_self_eq_zero,add_zero]

end

section



theorem direction_derivative_of_restriction {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (rest : ∀ a : K, a^(2^m)=a → a^d=a⁻¹) {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v)+1)^d+(u/(u+v))^d=directionSecant d u v := by
  rw [direction_scaled_partner hne,div_pow,div_pow,rest _ (direction_sum_fixed hu hv)]
  unfold directionSecant
  simp only [div_eq_mul_inv,inv_inv]
  ring

end

end MathFleet.W23.A401119
