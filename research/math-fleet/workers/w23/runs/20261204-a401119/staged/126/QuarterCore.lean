import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

def directionSecant (d : ℕ) (u v : K) : K := (u+v)*(u^d+v^d)

end

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem twice_index_card_le_diffUnif {ι : Type*} [Fintype ι] {n d : ℕ}
    (x : ι → GaloisField 2 n) (b : GaloisField 2 n)
    (hsep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (hout : ∀ i, (x i+1)^d+(x i)^d=b) :
    2*Fintype.card ι ≤ OMA.S_oeis_a401119.diffUnif n d := by
  classical
  let f : ι × Bool → GaloisField 2 n := fun p => if p.2 then x p.1+1 else x p.1
  have hn (y : GaloisField 2 n) : y≠y+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show y+0=y+1 by rw [add_zero];exact e))
  have hinj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    cases u <;> cases v
    · exact Prod.ext (hsep i j (Or.inl e)) rfl
    · have he : x i=x j+1 := e
      have hij := hsep i j (Or.inr he)
      subst j
      exact False.elim (hn (x i) he)
    · have he : x i+1=x j := e
      have hji := hsep j i (Or.inr he.symm)
      subst j
      exact False.elim (hn (x i) he.symm)
    · have he : x i+1=x j+1 := e
      exact Prod.ext (hsep i j (Or.inl (add_right_cancel he))) rfl
  have hmem : ∀ p ∈ (Set.univ:Set (ι × Bool)), f p ∈ differenceFiber d (1:GaloisField 2 n) b := by
    rintro ⟨i,v⟩ _
    cases v
    · exact hout i
    · change (x i+1+1)^d+(x i+1)^d=b
      rw [CharTwo.add_cancel_right,add_comm,hout]
  have hc := Set.ncard_le_ncard_of_injOn f hmem hinj.injOn
  have hi : 2*Fintype.card ι ≤ (differenceFiber d (1:GaloisField 2 n) b).ncard := by
    simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using hc
  exact hi.trans (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero)

section
variable {K : Type*} [Field K] [CharP K 2]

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

theorem direction_scaled_trace {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) :
    (u/(u+v))^(2^m)+u/(u+v)=(u+v)⁻¹ := by
  rw [div_pow,hu,direction_sum_fixed hu hv,←add_div]
  have h : u+1+u=1 := by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [h,one_div]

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

theorem direction_derivative_of_restriction {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (rest : ∀ a : K, a^(2^m)=a → a^d=a⁻¹) {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v)+1)^d+(u/(u+v))^d=directionSecant d u v := by
  rw [direction_scaled_partner hne,div_pow,div_pow,rest _ (direction_sum_fixed hu hv)]
  unfold directionSecant
  simp only [div_eq_mul_inv,inv_inv]
  ring

theorem direction_circle_unit_generator {m : ℕ} (hm : 0 < m) :
    ∃ a : (GaloisField 2 (m+m))ˣ, orderOf a=2^m+1 := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have hp : 0 < m+m := by omega
  obtain ⟨g,hg⟩:=(isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
  have order : orderOf g=q*q-1 := by rw [hg,Nat.card_units,GaloisField.card 2 (m+m) hp.ne',pow_add]
  have fact : q*q-1=(q+1)*(q-1) := by
    have a : q-1+1=q := Nat.sub_add_cancel qp
    have paired : (q+1)*(q-1)+1=q*q := calc
      _ = q*(q-1)+(q-1+1) := by ring
      _ = q*(q-1)+q := by rw [a]
      _ = q*(q-1+1) := by rw [mul_add,mul_one]
      _ = q*q := by rw [a]
    omega
  refine ⟨g^(orderOf g/(q+1)),orderOf_pow_orderOf_div ?_ ?_⟩
  · rw [hg];exact Nat.card_pos.ne'
  · exact ⟨q-1,order.trans fact⟩

theorem direction_from_circle_generator {K : Type*} [Field K] [CharP K 2] {m : ℕ} {w : K}
    (hw : w^(2^m+1)=1) (hne : w≠1) : ∃ u : K, u^(2^m)=u+1 ∧ (u+1)/u=w := by
  have hw0 : w≠0 := by intro e;rw [e,zero_pow (Nat.succ_ne_zero _)] at hw;exact zero_ne_one hw
  have hf : w^(2^m)=w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [←pow_succ,hw,inv_mul_cancel₀ hw0]
  have hd : w+1≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  let u:=(w+1)⁻¹
  have up : u+1=w/(w+1) := calc
    _ = (1+(w+1))/(w+1) := by rw [add_div,div_self hd,one_div]
    _ = _ := by rw [add_comm w 1,←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add]
  have hi : w⁻¹+1=(w+1)/w := by rw [add_div,div_self hw0,one_div,add_comm]
  refine ⟨u,?_,?_⟩
  · calc
      u^(2^m)=(w⁻¹+1)⁻¹ := by rw [show u=(w+1)⁻¹ from rfl,inv_pow,add_pow_char_pow,one_pow,hf]
      _=u+1 := by rw [hi,inv_div,up]
  · rw [up,show u=(w+1)⁻¹ from rfl]
    simp only [div_eq_mul_inv,inv_inv]
    rw [mul_assoc,inv_mul_cancel₀ hd,mul_one]

theorem mixed_circle_divisor_witness {m A : ℕ} (hm : 0 < m) (hA : 1 < A)
    (hdiv : A ∣ 2^m+1) : ∃ z : GaloisField 2 (m+m),
      z≠0 ∧ z≠1 ∧ z^A=1 ∧ z^(2^m)=z⁻¹ := by
  let K:=GaloisField 2 (m+m)
  obtain ⟨c,hc⟩:=direction_circle_unit_generator hm
  have hn : orderOf c≠0 := by rw [hc];omega
  let u:=c^(orderOf c/A)
  have horder : orderOf u=A := orderOf_pow_orderOf_div hn (hc.symm ▸ hdiv)
  have hUA : u^A=1 := by rw [← horder,pow_orderOf_eq_one]
  have hu : (u:K)^A=1 := congrArg Units.val hUA
  obtain ⟨j,hj⟩:=hdiv
  have full : (u:K)^(2^m+1)=1 := by rw [hj,pow_mul,hu,one_pow]
  refine ⟨u,u.ne_zero,?_,hu,?_⟩
  · intro e
    have ew : u=1 := Units.ext e
    rw [ew,orderOf_one] at horder
    omega
  · apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ,full,inv_mul_cancel₀ u.ne_zero]

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem parity_factors_coprime {m : ℕ} (hm : 0< m) :
    Nat.Coprime (2^m-1) (2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  rw [show 2^m+1=(2^m-1)+2 by omega, Nat.coprime_self_add_right]
  exact (two_coprime_mersenne hm).symm

end MathFleet.W23.A401119
