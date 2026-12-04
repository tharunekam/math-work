import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

section

theorem direction_pow_period_reduce {K : Type*} [Field K] {x : K} {N : ℕ} (hp : x^N=1) (a : ℕ) :
    x^a=x^(a%N) := calc
  _ = x^(a%N+N*(a/N)) := congrArg (fun i : ℕ=>x^i) (Nat.mod_add_div a N).symm
  _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]

end

section

theorem direction_full_modEq_power {n a b : ℕ} (hn : n≠0) (ha : a≠0) (hb : b≠0)
    (hc : Nat.ModEq (2^n-1) a b) (x : GaloisField 2 n) : x^a=x^b := by
  classical
  by_cases hz : x=0
  · rw [hz,zero_pow ha,zero_pow hb]
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hz
  exact (direction_pow_period_reduce hp a).trans
    ((congrArg (fun i : ℕ=>x^i) hc).trans (direction_pow_period_reduce hp b).symm)

end

section

open OMA.S_oeis_a401119

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

end

section

open OMA.S_oeis_a401119

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

end

section

open OMA.S_oeis_a401119

theorem gold_frobenius_index_period {u : ℕ} (hu : 0 < u) (k : ℕ) (x : GaloisField 2 u) :
    x^(2^k)=x^(2^(k%u)) := by
  apply direction_full_modEq_power hu.ne' (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder u 1 k

end

section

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

end

section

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

end

section

theorem norm_eight_exists_trace_one {m : ℕ} (hm : 0 < m) :
    ∃ z : GaloisField 2 (m+m), z^(2^m)=z+1 := by
  obtain ⟨a,ha⟩:=direction_circle_unit_generator hm
  have hc : (a.val : GaloisField 2 (m+m))^(2^m+1)=1 := by
    have h:=pow_orderOf_eq_one a
    rw [ha] at h
    exact congrArg Units.val h
  have hw : a.val≠1 := by
    intro e
    have he : a=1 := Units.ext e
    rw [he,orderOf_one] at ha
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  obtain ⟨z,hz,_⟩:=direction_from_circle_generator (m:=m) hc hw
  exact ⟨z,hz⟩

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_not_dvd_twice_of_quotient {m k : ℕ} (hm : 0 < m)
    (hr : 2 < m / Nat.gcd m k) : ¬m ∣ k+k := by
  let g := Nat.gcd m k
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m k
  have hgk : g ∣ k := Nat.gcd_dvd_right m k
  have hcop : Nat.Coprime (m/g) (k/g) := Nat.coprime_div_gcd_div_gcd (m:=m) (n:=k) hgp
  intro hd
  obtain ⟨t,ht⟩ := hd
  have hdiv : m/g ∣ 2*(k/g) := by
    refine ⟨t,Nat.eq_of_mul_eq_mul_right hgp ?_⟩
    calc
      (2*(k/g))*g=2*k := by rw [Nat.mul_assoc,Nat.div_mul_cancel hgk]
      _=m*t := by omega
      _=((m/g)*t)*g := by rw [Nat.mul_right_comm (m/g) t g,Nat.div_mul_cancel hgm]
  exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hdiv))

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_frobenius_twice_nonfixed {m k : ℕ} (hm : 0 < m) (hn : ¬m ∣ k+k) :
    ∃ w : GaloisField 2 m, (iterateFrobenius (GaloisField 2 m) 2 k)
      ((iterateFrobenius (GaloisField 2 m) 2 k) w)≠w := by
  let K := GaloisField 2 m
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
  have ho : orderOf z=2^m-1 := by rw [hz,Nat.card_units,GaloisField.card 2 m hm.ne']
  let j := (k+k)%m
  have hj : 0 < j := Nat.pos_of_ne_zero (fun e => hn (Nat.dvd_of_mod_eq_zero e))
  have hjm : j < m := Nat.mod_lt _ hm
  refine ⟨z.val,?_⟩
  intro hf
  change (z.val^(2^k))^(2^k)=z.val at hf
  rw [←pow_mul,←pow_add,gold_frobenius_index_period hm] at hf
  change z.val^(2^j)=z.val at hf
  have hpow : z^(2^j-1)=1 := by
    apply Units.ext
    change z.val^(2^j-1)=1
    apply mul_right_cancel₀ z.ne_zero
    rw [one_mul,←pow_succ,Nat.sub_add_cancel (Nat.two_pow_pos j),hf]
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  rw [ho] at hdiv
  have hlow := Nat.one_lt_two_pow hj.ne'
  have hlt : (2:ℕ)^j < 2^m := Nat.pow_lt_pow_right (by decide) hjm
  have hh := Nat.le_of_dvd (by omega : 0 < 2^j-1) hdiv
  omega

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_trace_output_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) (hq : 1 < q) (b : K) :
    (Finset.univ.filter (fun y : K => y+y^q=b)).card ≤ q := by
  classical
  let p : K[X] := X^q+(X-C b)
  have hdeg : p.natDegree=q := by
    dsimp [p]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact (natDegree_X_sub_C_le b).trans_lt hq),natDegree_X_pow]
  have hn : p ≠ 0 := by intro e;rw [e,natDegree_zero] at hdeg;omega
  have hs : Finset.univ.filter (fun y : K => y+y^q=b) ⊆ p.roots.toFinset := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    change p.eval x=0
    simp only [p,eval_add,eval_sub,eval_pow,eval_X,eval_C]
    linear_combination h
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg))

end

end MathFleet.W23.A401119
