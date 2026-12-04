import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem additive_agreement_pair_bound {K : Type*} [Field K] [CharP K 2]
    [Fintype K] [DecidableEq K] (f : K → K) (L : K →+ K) (s : Finset K) (D : ℕ)
    (hag : ∀ x ∈ s, f x = L x)
    (hD : ∀ a : K, a ≠ 0 →
      (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card ≤ D) :
    s.card * (s.card - 1) ≤ (Fintype.card K - 1) * D := by
  let inc : K × K → K := fun p => p.1 + p.2
  let T : Finset K := Finset.univ.erase 0
  have hmaps : Set.MapsTo inc (s.offDiag : Set (K × K)) (T : Set K) := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hz
    change p.1 + p.2 = 0 at hz
    exact (Finset.mem_offDiag.mp hp).2.2 (CharTwo.add_eq_zero.mp hz)
  have hcount (a : K) :
      (s.offDiag.filter (fun p => inc p = a)).card ≤
        (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card := by
    apply Finset.card_le_card_of_injOn (fun p : K × K => p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hp
      change x + y = a at he
      subst a
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (x + (x + y)) + f x = L (x + y)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hag y hy, hag x hx, map_add]
      exact add_comm _ _
    · rintro ⟨x,y⟩ hp ⟨w,z⟩ hq hfirst
      change x = w at hfirst
      subst w
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change x + y = a at h1
      change x + z = a at h2
      exact Prod.ext rfl (add_left_cancel (h1.trans h2.symm))
  calc
    s.card * (s.card - 1) = s.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ = ∑ a ∈ T, (s.offDiag.filter (fun p => inc p = a)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _a ∈ T, D := Finset.sum_le_sum fun a ha =>
      (hcount a).trans (hD a (Finset.mem_erase.mp ha).1)
    _ = (Fintype.card K - 1) * D := by
      simp [T, nsmul_eq_mul]

theorem power_additive_agreement_sieve {n d : ℕ} (hn : 0 < n)
    (L : GaloisField 2 n →+ GaloisField 2 n) (s : Finset (GaloisField 2 n))
    (hag : ∀ x ∈ s, x ^ d = L x) :
    s.card * (s.card - 1) ≤ (2 ^ n - 1) * diffUnif n d := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hD (a : GaloisField 2 n) (ha : a ≠ 0) :
      (Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)).card ≤
        diffUnif n d := by
    let t := Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)
    have heq : (t : Set (GaloisField 2 n)) = differenceFiber d a (L a) := by
      ext x
      simp [t, differenceFiber]
    calc
      t.card = (t : Set (GaloisField 2 n)).ncard := (Set.ncard_coe_finset t).symm
      _ = (differenceFiber d a (L a)).ncard := congrArg Set.ncard heq
      _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d a (L a) ha
  have hh := additive_agreement_pair_bound (fun x : GaloisField 2 n => x^d) L s
    (diffUnif n d) hag hD
  simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne'] using hh

theorem power_agreement_finset {K : Type*} [Field K] [Finite K]
    {g d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hg : g ∣ Nat.card K - 1) (hde : Nat.ModEq g d e) :
    ∃ s : Finset K, s.card = g + 1 ∧ ∀ x ∈ s, x ^ d = x ^ e := by
  classical
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hgo : g ∣ orderOf v := by rwa [hv, Nat.card_units]
  have hnz : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let H := Subgroup.zpowers (v ^ (orderOf v / g))
  have hcardH : Nat.card H = g := by
    change Nat.card (Subgroup.zpowers (v ^ (orderOf v / g))) = g
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hnz hgo]
  let : Fintype H := Fintype.ofFinite H
  let f : H → K := fun u => ((u : Kˣ) : K)
  have hf : Function.Injective f := fun u v h => Subtype.ext (Units.ext h)
  have hzero : (0 : K) ∉ Finset.univ.image f := by
    intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact (u : Kˣ).ne_zero hu
  refine ⟨insert 0 (Finset.univ.image f), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ hf,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcardH]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [zero_pow hd, zero_pow he]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hup : u ^ g = 1 := by rw [← hcardH]; exact pow_card_eq_one'
      have hu := pow_eq_pow_of_modEq hde hup
      have hu' := congrArg (fun y : H => ((y : Kˣ) : K)) hu
      simpa only [f, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hu'

theorem frobenius_agreement_divisor_sieve {n d g : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    (i : ℕ) (hg : g ∣ 2 ^ n - 1) (hde : Nat.ModEq g d (2 ^ i)) :
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
  obtain ⟨s, hs, hag⟩ := power_agreement_finset (K := GaloisField 2 n) hd
    (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) (hcard.symm ▸ hg) hde
  let L := (iterateFrobenius (GaloisField 2 n) 2 i).toAddMonoidHom
  have hl (x : GaloisField 2 n) : L x = x^(2^i) := iterateFrobenius_def ..
  have hh := power_additive_agreement_sieve hn L s (fun x hx => (hag x hx).trans (hl x).symm)
  simpa only [hs, Nat.add_sub_cancel] using hh

theorem frobenius_agreement_gcd_sieve {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ) :
    let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
  have hdiff : g ∣ max d (2 ^ i) - min d (2 ^ i) := Nat.gcd_dvd_left _ _
  have hmod : Nat.ModEq g d (2 ^ i) := by
    rcases le_total d (2 ^ i) with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_right h, min_eq_left h] using hdiff)
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_left h, min_eq_right h] using hdiff)).symm
  exact frobenius_agreement_divisor_sieve hn hd i (Nat.gcd_dvd_right _ _) hmod

theorem frobenius_agreement_exclusion {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ)
    (hbig : let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
      (2 ^ n - 1) * 4 < (g + 1) * g) : diffUnif n d ≠ 4 := by
  intro h
  have hs := frobenius_agreement_gcd_sieve hn hd i
  rw [h] at hs
  exact (Nat.not_lt_of_ge hs) hbig

end

section

variable {K : Type*} [Field K] [CharP K 2]

def minusNihoExponent (m t : ℕ) : ℕ := (2^m-1)*t-1

theorem power_pred_div (s : ℕ) (hs : 0<s) (x : K) (hx : x≠0) :
    x^(s-1) = x^s/x := by
  apply (eq_div_iff hx).mpr
  rw [← pow_succ, Nat.sub_add_cancel hs]

theorem minus_niho_power (m t : ℕ) (hm : 0<m) (ht : 0<t) (x : K) (hx : x≠0) :
    x^minusNihoExponent m t = ((x^(2^m))/x)^t / x := by
  have hq : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hs : 0 < 2^m-1 := by omega
  unfold minusNihoExponent
  rw [power_pred_div _ (Nat.mul_pos hs ht) x hx, pow_mul,
    power_pred_div _ (by omega : 0<2^m) x hx]

theorem minus_niho_on_subfield {m t : ℕ} (hm : 2≤m) (ht : 0<t) (x : K)
    (hfix : x^(2^m)=x) : x^minusNihoExponent m t=x⁻¹ := by
  by_cases hx : x=0
  · subst x
    have hq : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hs : 3 ≤ (2^m-1)*t := by
      calc
        3 ≤ 2^m-1 := by omega
        _ ≤ (2^m-1)*t := Nat.le_mul_of_pos_right _ ht
    have hd : minusNihoExponent m t≠0 := by unfold minusNihoExponent; omega
    rw [zero_pow hd,inv_zero]
  · rw [minus_niho_power m t (by omega) ht x hx, hfix, div_self hx, one_pow, one_div]

theorem trace_one_coordinate_nonzero (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    subst x
    rw [zero_pow (pow_ne_zero m (by decide : (2:ℕ)≠0)),zero_add] at htr
    exact zero_ne_one htr
  · intro h
    have hx : x = 1 := CharTwo.add_eq_zero.mp h
    rw [hx,one_pow,hx ▸ h] at htr
    exact one_ne_zero htr

theorem trace_one_conjugate (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    (x+1)^(2^m)=x := by
  rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]

theorem trace_one_dickson_product (w : K) (hw : w≠0) (t : ℕ) :
    (w^2+1)*((w^2)^t + ((w^2)⁻¹)^t/(w^2)) =
      (w+w⁻¹)*(w^(2*t+1)+(w^(2*t+1))⁻¹) := by
  have hcomm : (w^2)^t = (w^t)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [pow_succ, pow_mul, inv_pow, hcomm]
  have ht : w^t≠0 := pow_ne_zero _ hw
  field_simp
  <;> ring

theorem trace_one_minus_niho_derivative {m t : ℕ} (hm : 0<m) (ht : 0<t) (x w : K)
    (htr : x^(2^m)=x+1) (hw : w^2=(x+1)/x) :
    (x+1)^minusNihoExponent m t+x^minusNihoExponent m t =
      (w+w⁻¹)*(w^(2*t+1)+(w^(2*t+1))⁻¹) := by
  obtain ⟨hx,hy⟩ := trace_one_coordinate_nonzero m x htr
  have hwp : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hw
    exact (div_ne_zero hy hx) hw.symm
  have hratio : x/(x+1)=(w^2)⁻¹ := by rw [hw,inv_div]
  have hmul : w^2*x=x+1 := (eq_div_iff hx).mp hw
  have hrec : x⁻¹ = w^2+1 := by
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx,add_mul,hmul,one_mul,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [minus_niho_power m t hm ht (x+1) hy, minus_niho_power m t hm ht x hx,
    trace_one_conjugate m x htr,htr,hratio,← hw,← trace_one_dickson_product w hwp]
  calc
    ((w^2)⁻¹)^t/(x+1)+(w^2)^t/x = x⁻¹*((w^2)^t+((w^2)⁻¹)^t/(w^2)) := by
      rw [← hmul]
      field_simp
      <;> ring
    _ = _ := by rw [hrec]

end

end MathFleet.W23.A401119
