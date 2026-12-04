import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SeventhConic
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0< w) :
    (packedValue (X : K[X]) w a).natDegree< w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree< k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0< w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0< n)]
    omega)

end

section



theorem packed_conic_base_witness {n red h k u v s iu iv iw isv : ℕ}
    (hn : 2≤ n) (hf : packedPow n red 2 (n+1) (2^n)=2)
    (hc : packedConicWords n red h k u v s iu iv iw isv) :
    ∃ a b : GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 n) b=0 ∧ a≠0 ∧ b≠0 ∧ a≠b ∧
      a^2+a*b+b^2=1 ∧ 1+a+a^3≠0 := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob hn hf
  let V := packedValue z n
  have h2 := CharTwo.add_self_eq_zero (1 : GaloisField 2 n)
  have vmul (x y : ℕ) : V (packedMul n red x y)=V x*V y :=
    packed_mul_sound z h2 n red x y hz
  have vadd (x y : ℕ) : V (x ^^^ y)=V x+V y := packed_value_xor z h2 n x y
  have vone : V 1=1 := packed_value_one z (by omega)
  have nonzero (x y : ℕ) (ht : packedMul n red x y=1) : V x≠0 := by
    intro hx
    have he := vmul x y
    rw [ht,vone,hx,zero_mul] at he
    exact one_ne_zero he
  obtain ⟨hh,hk,hconic,hcubic,hu,hv,hd,hs⟩ := hc
  have aeq : (V h)^2+V h=V u := by
    simpa only [vadd,vmul,pow_two] using congrArg V hh
  have beq : (V k)^2+V k=V v := by
    simpa only [vadd,vmul,pow_two] using congrArg V hk
  have heq : (V u)^2+(V u)*(V v)+(V v)^2=1 := by
    simpa only [vadd,vmul,vone,pow_two] using congrArg V hconic
  have hse : 1+V u+(V u)^3=V s := by
    rw [show (V u)^3=((V u)*(V u))*(V u) by ring]
    simpa only [vadd,vmul,vone] using congrArg V hcubic
  refine ⟨V u,V v,(galoisField_artinSchreier_iff_algebraTrace (by omega) _).mp ⟨V h,aeq⟩,
    (galoisField_artinSchreier_iff_algebraTrace (by omega) _).mp ⟨V k,beq⟩,
    nonzero u iu hu,nonzero v iv hv,?_,heq,fun hzero => nonzero s isv hs (hse.symm.trans hzero)⟩
  intro hsame
  apply nonzero (u ^^^ v) iw hd
  rw [vadd,hsame,CharTwo.add_self_eq_zero]

theorem norm_eight_conic_base_seven :
    ∃ u v : GaloisField 2 7, Algebra.trace (ZMod 2) (GaloisField 2 7) u=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 7) v=0 ∧ u≠0 ∧ v≠0 ∧ u≠v ∧
      u^2+u*v+v^2=1 ∧ 1+u+u^3≠0 := by
  apply packed_conic_base_witness (red:=3) (h:=8) (k:=2) (u:=72) (v:=6)
    (s:=127) (iu:=99) (iv:=63) (iw:=95) (isv:=64)
  · decide
  · decide +kernel
  · unfold packedConicWords
    decide +kernel

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def kloInvPhase (χ : K → ℤ) (x : K) : ℤ := if x=0 then 0 else χ x⁻¹

end

section

open scoped BigOperators
variable {K I : Type*}

def kloSpectral [Field K] [Fintype I] (χ : K → ℤ) (g : I → K) (f : I → ℤ) (a : K) : ℤ :=
  ∑ i, f i * χ (a * g i)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def binaryKloosterman [Fintype K] (χ : K → ℤ) (a : K) : ℤ :=
  kloSpectral χ id (kloInvPhase χ) a

end

section

open scoped BigOperators

noncomputable def kloTraceSign (m : ℕ) (x : GaloisField 2 m) : ℤ :=
  if Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 then 1 else -1

end

section

open scoped BigOperators
variable {K : Type*}

def kloConicForm [Field K] (u v : K) : K := u^2+u*v+v^2

end

section

open scoped BigOperators

noncomputable def kloTraceZeroConic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    Finset (GaloisField 2 m × GaloisField 2 m) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧
    Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def kloConicSum (w : K → K → ℤ) : ℤ :=
  ∑ u : K, ∑ v : K, if kloConicForm u v=1 then w u v else 0

def kloGoodConic (χ : K → ℤ) : Finset (K × K) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1)

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_AS_sign_square_input [Field K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (x : K) : χ (x^2)=χ x := by
  have hh := (hA (x^2+x)).mp ⟨x,rfl⟩
  rw [ha] at hh
  rcases hs x with h|h <;> rw [h] at hh ⊢ <;> omega

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

theorem klo_denominator_equal [CharP K 2] (u v : K) :
    (u*(u+1))⁻¹=(v*(v+1))⁻¹ ↔ v=u ∨ v=u+1 := by
  rw [inv_inj]
  constructor
  · intro h
    have hp : (v-u)*(v+u+1)=0 := by
      calc
        _=v*(v+1)-u*(u+1) := by ring
        _=0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using h))
  · rintro (rfl | rfl)
    · rfl
    · rw [CharTwo.add_cancel_right,mul_comm]

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_as_fiber_size [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (χ : K → ℤ) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (z : K) :
    (∑ v : K, if v^2+v=z then (1:ℤ) else 0)=1+χ z := by
  by_cases h : ∃ y : K, y^2+y=z
  · have hz := (hA z).mp h
    obtain ⟨y,hy⟩ := h
    have hn : y≠y+1 := fun h => zero_ne_one (add_left_cancel ((add_zero y).trans h))
    have hp (v : K) : v^2+v=z ↔ v=y ∨ v=y+1 := by
      rw [← klo_denominator_equal,inv_inj,←hy]
      constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    calc
      _=∑ v : K, ((if v=y then (1:ℤ) else 0)+(if v=y+1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hp]
        by_cases h0 : v=y
        · subst v
          simp [hn]
        by_cases h1 : v=y+1
        · subst v
          simp [Ne.symm hn]
        simp [h0,h1]
      _=_ := by rw [Finset.sum_add_distrib,hz]; simp
  · have hz : χ z= -1 := (hs z).resolve_left (fun hh => h ((hA z).mpr hh))
    have hne (v : K) : v^2+v≠z := fun hv => h ⟨v,hv⟩
    simp [hne,hz]

theorem klo_conic_scale_iff [Field K] [CharP K 2] {u : K} (hu : u≠0) (t : K) :
    kloConicForm u (u*t)=1 ↔ t^2+t=1+(u⁻¹)^2 := by
  have hse : (1+(u⁻¹)^2)*u^2=u^2+1 := by
    rw [add_mul,one_mul,← mul_pow,inv_mul_cancel₀ hu,one_pow]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    calc
      _=(u^2+u^2)+(t^2+t)*u^2 := by rw [CharTwo.add_self_eq_zero,zero_add]
      _=u^2+kloConicForm u (u*t) := by unfold kloConicForm; ring
      _=u^2+1 := by rw [h]
      _=_ := hse.symm
  · intro h
    calc
      _=u^2+(t^2+t)*u^2 := by unfold kloConicForm; ring
      _=u^2+(u^2+1) := by rw [h,hse]
      _=1 := by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem klo_conic_zero_iff [Field K] [CharP K 2] (v : K) :
    kloConicForm 0 v=1 ↔ v=1 := by
  constructor
  · intro h
    have hv : v^2=1 := by simpa [kloConicForm] using h
    have hmul : (v-1)*(v+1)=0 := by
      calc
        _=v^2-1 := by ring
        _=0 := by rw [hv,sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exact CharTwo.add_eq_zero.mp h
  · rintro rfl
    simp [kloConicForm]

theorem klo_conic_row [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (χ : K → ℤ) (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (u : K) :
    (∑ v : K, if kloConicForm u v=1 then (1:ℤ) else 0) = 1+χ 1*kloInvPhase χ u := by
  by_cases hu : u=0
  · subst u
    simp [klo_conic_zero_iff,kloInvPhase]
  calc
    _=∑ t : K, if kloConicForm u (u*t)=1 then (1:ℤ) else 0 :=
      ((Equiv.mulLeft₀ u hu).sum_comp (fun v : K => if kloConicForm u v=1 then (1:ℤ) else 0)).symm
    _=∑ t : K, if t^2+t=1+(u⁻¹)^2 then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [klo_conic_scale_iff hu]
    _=1+χ (1+(u⁻¹)^2) := klo_as_fiber_size χ hs hA _
    _=_ := by rw [ha,klo_AS_sign_square_input χ ha hs hA,kloInvPhase,if_neg hu]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem klo_conic_sum_first [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) (f : K → ℤ) :
    kloConicSum (fun u _ => f u)=∑ u, f u*(1+χ 1*kloInvPhase χ u) := by
  unfold kloConicSum
  apply Finset.sum_congr rfl
  intro u _
  rw [←klo_conic_row χ ha hs hA u,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

theorem klo_inverse_phase_sum (χ : K → ℤ) (h0 : χ 0=1) (hz : (∑ x : K, χ x)=0) :
    (∑ x : K, kloInvPhase χ x)= -1 := by
  have hp (x : K) : kloInvPhase χ x=χ x⁻¹-(if x=0 then (1:ℤ) else 0) := by
    by_cases hx : x=0
    · subst x
      simp [kloInvPhase,h0]
    · simp [kloInvPhase,hx]
  simp_rw [hp,Finset.sum_sub_distrib]
  rw [show (∑ x : K, χ x⁻¹)=(∑ x : K, χ x) from (Equiv.inv K).sum_comp χ,hz]
  simp

theorem klo_conic_affine_count [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hs : ∀ x, χ x=1 ∨ χ x= -1) (hz : (∑ x : K, χ x)=0)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    kloConicSum (fun (_ _ : K) => 1)=(Fintype.card K:ℤ)-χ 1 := by
  rw [klo_conic_sum_first χ ha hs hA (fun _ => 1)]
  simp only [one_mul,Finset.sum_add_distrib,←Finset.mul_sum,klo_inverse_phase_sum χ h0 hz]
  simp
  ring

theorem klo_conic_first_character [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (hs : ∀ x, χ x=1 ∨ χ x= -1)
    (hz : (∑ x : K, χ x)=0) (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    kloConicSum (fun u _ => χ u)=χ 1*binaryKloosterman χ 1 := by
  rw [klo_conic_sum_first χ ha hs hA χ]
  calc
    _=(∑ u : K, χ u)+χ 1*(∑ u : K, kloInvPhase χ u*χ u) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _=_ := by simp only [hz,zero_add,binaryKloosterman,kloSpectral,id_eq,one_mul]

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_conic_shear [Field K] [CharP K 2] (u v : K) :
    kloConicForm u (v+u)=kloConicForm u v := by
  have hs : (v+u)^2=v^2+u^2 := by
    change (v+u)^(2^1)=v^(2^1)+u^(2^1)
    rw [add_pow_char_pow]
  calc
    _=kloConicForm u v+(u^2+u^2) := by unfold kloConicForm; rw [hs]; ring
    _=_ := by rw [CharTwo.add_self_eq_zero,add_zero]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem klo_conic_shear_sum [CharP K 2] (f : K → ℤ) :
    kloConicSum (fun u v => f (u+v))=kloConicSum (fun _ v => f v) := by
  unfold kloConicSum
  apply Finset.sum_congr rfl
  intro u _
  calc
    _=∑ v : K, if kloConicForm u (v+u)=1 then f (v+u) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [klo_conic_shear,add_comm u v]
    _=_ := (Equiv.addRight u).sum_comp (fun v : K => if kloConicForm u v=1 then f v else 0)

theorem klo_conic_sum_add (f g : K → K → ℤ) :
    kloConicSum (fun u v => f u v+g u v)=kloConicSum f+kloConicSum g := by
  unfold kloConicSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

end

section

open scoped BigOperators
variable {K : Type*}

theorem klo_conic_symm [Field K] (u v : K) : kloConicForm u v=kloConicForm v u := by
  unfold kloConicForm
  ring

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem klo_conic_swap_sum (f : K → ℤ) :
    kloConicSum (fun _ v => f v)=kloConicSum (fun u _ => f u) := by
  unfold kloConicSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [klo_conic_symm v u]

theorem klo_good_conic_card_sum (χ : K → ℤ) :
    ((kloGoodConic χ).card:ℤ)=
      ∑ u : K, ∑ v : K, if kloConicForm u v=1 ∧ χ u=1 ∧ χ v=1 then (1:ℤ) else 0 := by
  calc
    _=∑ p ∈ kloGoodConic χ, (1:ℤ) := by simp
    _=∑ p : K × K, if kloConicForm p.1 p.2=1 ∧ χ p.1=1 ∧ χ p.2=1 then (1:ℤ) else 0 := by
      rw [kloGoodConic,Finset.sum_filter]
    _=_ := Finset.sum_finset_product' Finset.univ Finset.univ (fun _ => Finset.univ) (fun _ => by simp)

theorem klo_conic_count_identity [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hs : ∀ x, χ x=1 ∨ χ x= -1) (hz : (∑ x : K, χ x)=0)
    (hA : ∀ z, (∃ y : K, y^2+y=z) ↔ χ z=1) :
    4*((kloGoodConic χ).card:ℤ)=(Fintype.card K:ℤ)-χ 1+3*χ 1*binaryKloosterman χ 1 := by
  calc
    _=kloConicSum (fun u v => 1+χ u+χ v+χ (u+v)) := by
      rw [klo_good_conic_card_sum,Finset.mul_sum]
      unfold kloConicSum
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [ha]
      rcases hs u with hu|hu <;> rcases hs v with hv|hv <;>
        rw [hu,hv] <;> split_ifs <;> omega
    _=kloConicSum (fun (_ _ : K) => 1)+kloConicSum (fun u _ => χ u)+
        kloConicSum (fun _ v => χ v)+kloConicSum (fun u v => χ (u+v)) := by
      rw [klo_conic_sum_add (fun u v => 1+χ u+χ v) (fun u v => χ (u+v)),
        klo_conic_sum_add (fun u _ => 1+χ u) (fun _ v => χ v),
        klo_conic_sum_add (fun _ _ => 1) (fun u _ => χ u)]
    _=_ := by
      rw [klo_conic_shear_sum,klo_conic_swap_sum,klo_conic_first_character χ ha hs hz hA,
        klo_conic_affine_count χ h0 ha hs hz hA]
      ring

end

section

open scoped BigOperators

theorem klo_trace_sign_one_iff (m : ℕ) (x : GaloisField 2 m) :
    kloTraceSign m x=1 ↔ Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 := by
  unfold kloTraceSign
  split_ifs with h <;> simp [h]

theorem klo_good_eq_trace_conic (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    kloGoodConic (kloTraceSign m)=kloTraceZeroConic m := by
  ext p
  simp only [kloGoodConic,kloTraceZeroConic,Finset.mem_filter,klo_trace_sign_one_iff]

theorem klo_trace_sign_add (m : ℕ) (x y : GaloisField 2 m) :
    kloTraceSign m (x+y)=kloTraceSign m x*kloTraceSign m y := by
  unfold kloTraceSign
  rw [map_add]
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) x=a
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) y=b
  fin_cases a <;> fin_cases b <;> decide

end

end MathFleet.W23.A401119
