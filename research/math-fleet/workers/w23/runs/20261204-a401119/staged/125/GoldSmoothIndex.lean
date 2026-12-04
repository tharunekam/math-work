import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SmoothIndexField
import FleetResearch.W23.A401119.SmoothIndexProjection
import FleetResearch.W23.A401119.SmoothIndexAgreement
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem negative_gold_residue {n d t k : ℕ} (ht : 2 ≤ t) (hD : t∣n)
    (hM : 2^n-1∣d+(2^k+1)) :
    d%(2^t-1)=(2^t-1)-(2^(k%t)+1) := by
  let M:=2^t-1
  have hr:=power_lt_modulus ht (Nat.mod_lt k (by omega : 0 < t))
  have hp : Nat.ModEq M (2^k) (2^(k%t)) := by
    simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder t 1 k
  have h0 : Nat.ModEq M (d+(2^k+1)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ((subfield_mersenne_dvd hD).trans hM)
  have hR : Nat.ModEq M ((M-(2^(k%t)+1))+(2^(k%t)+1)) 0 := by
    rw [Nat.sub_add_cancel (by change 2^(k%t)+1 ≤ 2^t-1;omega)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hR.symm)
  change d%M=(M-(2^(k%t)+1))%M at h
  have hl : M-(2^(k%t)+1)< M:=by dsimp [M];omega
  exact h.trans (Nat.mod_eq_of_lt hl)

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

end

section

open OMA.S_oeis_a401119

theorem negative_gold_multiple_10_index {n d k : ℕ} (hn : 0 < n) (hD : 10∣n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4)
    (hM : 2^n-1∣d+(2^k+1)) : 10∣k := by
  have hr:=negative_gold_residue (t:=10) (by decide) hD hM
  change d%1023=1023-(2^(k%10)+1) at hr
  have hunit:=subfield_unit_residue (by decide : 2 ≤ 10) hD hu.gcd_eq_one
  change d%1023∈Finset.Icc 1 1022 ∧ Nat.Coprime (d%1023) 1023 at hunit
  have hpos:=Nat.ne_of_gt (Finset.mem_Icc.mp hunit.1).1
  have hb:=diffUnif_subfield_mod_le (by decide : 10≠0) hn.ne' hD d hd hpos
  change diffUnif 10 (d%1023) ≤ diffUnif n d at hb
  let j:Fin 10:=⟨k%10,Nat.mod_lt _ (by decide)⟩
  have hc:=neg_gold_chart_10 j (hr ▸ hunit.2)
  change k%10=0 ∨ ∃ r∈([1018, 1006]:List ℕ), ∃ i:Fin 10, 1023-(2^(k%10)+1)=(2^i.val*r)%1023 at hc
  rcases hc with h|⟨r,hrl,i,hi⟩
  · exact Nat.dvd_of_mod_eq_zero h
  · obtain ⟨q0,q1⟩:=neg_gold_rows_10
    have hrp : 0 < r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      omega
    have hneg : 6 ≤ diffUnif 10 r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      rcases hrl with rfl|rfl <;> assumption
    have he:=diffUnif_eq_of_frobenius_or_inverse_residue (t:=10) (d:=d%1023) (r:=r) (j:=i.val)
      (by decide) hpos hrp.ne' i.isLt (Or.inl (hr.trans hi))
    omega

theorem neg_gold_chart_14 : ∀ j : Fin 14,
    let e:=16383-(2^j.val+1)
    Nat.Coprime e 16383 → j.val=0 ∨
      ∃ r∈([16378, 16366, 16318]:List ℕ), ∃ i:Fin 14, e=(2^i.val*r)%16383 := by decide +kernel

def fourteenOrderChecks : List (ℕ × ℕ) := [(3,8648),(43,11854),(127,4380)]

set_option maxRecDepth 8000 in
theorem fourteen_model_checks : packedPow 14 43 2 15 16384 = 2 ∧ packedPow 14 43 2 14 16383 = 1 ∧
    fourteenOrderChecks.all (fun pt =>
      packedMul 14 43 ((packedPow 14 43 2 14 (16383/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem fourteen_prime_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 16383) :
    ∃ x : ℕ, (p,x) ∈ fourteenOrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (16383:ℕ) ≠ 0)
  have hset : (16383:ℕ).primeFactors = {3,43,127} := by decide +kernel
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨8648,by decide⟩
  · exact ⟨11854,by decide⟩
  · exact ⟨4380,by decide⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem neg_gold_rows_14 : 6 ≤ diffUnif 14 16378 ∧ 6 ≤ diffUnif 14 16366 ∧ 6 ≤ diffUnif 14 16318 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=14) (red:=43) (by decide) fourteen_model_checks.1
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 14) z hz fourteen_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩:=fourteen_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp fourteen_model_checks.2.2 (p,x) hx)⟩)
  have hi:=(packed_model_bijective (by decide) z hz ho).1
  have h0:=packed_collision_six (k:=14) (d:=16378) (b:=9076) z (by decide : 0 < 14) hz hi [13670,16239,9163] (by decide +kernel)
  have h1:=packed_collision_six (k:=14) (d:=16366) (b:=6452) z (by decide : 0 < 14) hz hi [2377,12314,6460] (by decide +kernel)
  have h2:=packed_collision_six (k:=14) (d:=16318) (b:=14429) z (by decide : 0 < 14) hz hi [8729,4867,9993] (by decide +kernel)
  exact ⟨h0,h1,h2⟩

theorem negative_gold_multiple_14_index {n d k : ℕ} (hn : 0 < n) (hD : 14∣n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4)
    (hM : 2^n-1∣d+(2^k+1)) : 14∣k := by
  have hr:=negative_gold_residue (t:=14) (by decide) hD hM
  change d%16383=16383-(2^(k%14)+1) at hr
  have hunit:=subfield_unit_residue (by decide : 2 ≤ 14) hD hu.gcd_eq_one
  change d%16383∈Finset.Icc 1 16382 ∧ Nat.Coprime (d%16383) 16383 at hunit
  have hpos:=Nat.ne_of_gt (Finset.mem_Icc.mp hunit.1).1
  have hb:=diffUnif_subfield_mod_le (by decide : 14≠0) hn.ne' hD d hd hpos
  change diffUnif 14 (d%16383) ≤ diffUnif n d at hb
  let j:Fin 14:=⟨k%14,Nat.mod_lt _ (by decide)⟩
  have hc:=neg_gold_chart_14 j (hr ▸ hunit.2)
  change k%14=0 ∨ ∃ r∈([16378, 16366, 16318]:List ℕ), ∃ i:Fin 14, 16383-(2^(k%14)+1)=(2^i.val*r)%16383 at hc
  rcases hc with h|⟨r,hrl,i,hi⟩
  · exact Nat.dvd_of_mod_eq_zero h
  · obtain ⟨q0,q1,q2⟩:=neg_gold_rows_14
    have hrp : 0 < r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      omega
    have hneg : 6 ≤ diffUnif 14 r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      rcases hrl with rfl|rfl|rfl <;> assumption
    have he:=diffUnif_eq_of_frobenius_or_inverse_residue (t:=14) (d:=d%16383) (r:=r) (j:=i.val)
      (by decide) hpos hrp.ne' i.isLt (Or.inl (hr.trans hi))
    omega

theorem cubic_index_two_nonzero_residues {n k : ℕ} (hn : 0 < n)
    (hC : 3*Nat.gcd n k∣n) :
    k%(3*Nat.gcd n k)=Nat.gcd n k ∨ k%(3*Nat.gcd n k)=2*Nat.gcd n k := by
  let t:=Nat.gcd n k
  have ht : 0 < t:=Nat.gcd_pos_of_pos_left k hn
  have hpos : 0 < 3*t:=by omega
  have hh:=Nat.mod_add_div k (3*t)
  have hpiece : t∣3*t*(k/(3*t)):=(dvd_mul_left t 3).trans (dvd_mul_right _ _)
  have hR : t∣k%(3*t):=by
    rw [show k%(3*t)=k-(3*t)*(k/(3*t)) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right n k) hpiece
  obtain ⟨u,hu⟩:=hR
  have hl:=Nat.mod_lt k hpos
  rw [hu] at hl
  have hul : u < 3 := by
    by_contra! e
    have hh:=Nat.mul_le_mul_left t e
    rw [Nat.mul_comm t 3] at hh
    omega
  have hune : u≠0 := by
    intro e
    have hzero : k%(3*t)=0:=by rw [hu,e,Nat.mul_zero]
    have hd : 3*t∣t:=Nat.dvd_gcd hC (Nat.dvd_of_mod_eq_zero hzero)
    have := Nat.le_of_dvd ht hd
    omega
  change k%(3*t)=t ∨ k%(3*t)=2*t
  rcases (show u=1 ∨ u=2 by omega) with h|h
  · left;rw [hu,h,Nat.mul_one]
  · right;rw [hu,h,Nat.mul_comm]

theorem cubic_norm_factorization (t : ℕ) :
    2^(3*t)-1=(2^t-1)*(2^(2*t)+2^t+1) := by
  let q:ℕ:=2^t
  have hp : 0 < q:=by dsimp [q];positivity
  have he : 2^(3*t)=q^3 := by dsimp [q];rw [←pow_mul,Nat.mul_comm t _]
  have hf : 2^(2*t)=q^2 := by dsimp [q];rw [←pow_mul,Nat.mul_comm t _]
  rw [he,hf]
  change q^3-1=(q-1)*(q^2+q+1)
  obtain ⟨u,hu⟩ : ∃ u, q=u+1:=⟨q-1,by omega⟩
  rw [hu,Nat.add_sub_cancel]
  have h : (u+1)^3=u*((u+1)^2+(u+1)+1)+1:=by ring
  omega

end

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
      simp [T]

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

end

section

open OMA.S_oeis_a401119

theorem subfield_frobenius_agreement_sieve {t n d g : ℕ} (ht : 0 < t) (hn : 0 < n)
    (htn : t ∣ n) (hd : d ≠ 0) (i : ℕ) (hg : g ∣ 2 ^ t - 1)
    (hde : Nat.ModEq g d (2 ^ i)) : (g + 1) * g ≤ (2 ^ t - 1) * diffUnif n d := by
  exact (frobenius_agreement_divisor_sieve ht hd i hg hde).trans
    (Nat.mul_le_mul_left _ (diffUnif_subfield_le ht.ne' hn.ne' htn d))

theorem cubic_norm_agreement_gap {t n d i : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hdiv : 3*t∣n) (hd : d≠0) (hs : Nat.ModEq (2^(2*t)+2^t+1) d (2^i)) :
    2^t+3 ≤ diffUnif n d := by
  let q:ℕ:=2^t
  let g:ℕ:=2^(2*t)+2^t+1
  have hf : 2^(2*t)=q^2 := by dsimp [q];rw [←pow_mul,Nat.mul_comm t _]
  have hg : g=q^2+q+1:=by dsimp [g];rw [hf]
  have hM : 2^(3*t)-1=(q-1)*g:=cubic_norm_factorization t
  have hgdiv : g∣2^(3*t)-1:=by rw [hM];exact dvd_mul_left _ _
  have h:=subfield_frobenius_agreement_sieve (by omega : 0 < 3*t) hn hdiv hd i hgdiv hs
  by_contra! e
  have hδ : diffUnif n d ≤ q+2:=by change diffUnif n d < q+3 at e;omega
  have hp : 0 < q:=Nat.two_pow_pos t
  have hc : ((q-1)*g)*(q+2)<(g+1)*g := by
    obtain ⟨u,hu⟩ : ∃ u, q=u+1:=⟨q-1,by omega⟩
    rw [hg,hu,Nat.add_sub_cancel]
    nlinarith
  rw [hM] at h
  exact (Nat.not_lt_of_ge (h.trans (Nat.mul_le_mul_left _ hδ))) hc

theorem negative_gold_three_step {t n d k : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hdiv : 3*t∣n) (hd : d≠0) (hM : 2^n-1∣d+(2^k+1))
    (hk : k%(3*t)=t ∨ k%(3*t)=2*t) : 2^t+3 ≤ diffUnif n d := by
  let g:=2^(2*t)+2^t+1
  have hg : g ∣ 2^(3*t)-1 := by rw [cubic_norm_factorization];exact dvd_mul_left _ _
  have h0 : Nat.ModEq g (d+(2^k+1)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ((hg.trans (subfield_mersenne_dvd hdiv)).trans hM)
  have hp : Nat.ModEq g (2^k) (2^(k%(3*t))) := by
    apply Nat.ModEq.of_dvd hg
    simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder (3*t) 1 k
  rcases hk with h|h
  · rw [h] at hp
    have hb : Nat.ModEq g (2^(2*t)+(2^t+1)) 0 := by
      apply Nat.modEq_zero_iff_dvd.mpr
      dsimp [g];rw [←Nat.add_assoc]
    have hD:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hb.symm)
    exact cubic_norm_agreement_gap ht hn hdiv hd hD
  · rw [h] at hp
    have hb : Nat.ModEq g (2^t+(2^(2*t)+1)) 0 := by
      apply Nat.modEq_zero_iff_dvd.mpr
      dsimp [g];rw [←Nat.add_assoc,Nat.add_comm (2^t) (2^(2*t))]
    have hD:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hb.symm)
    exact cubic_norm_agreement_gap ht hn hdiv hd hD

theorem negative_gold_no_cubic_index {n k d : ℕ} (hn : 0 < n)
    (hd : d≠0) (ha : diffUnif n d ≤ 4) (hM : 2^n-1∣d+(2^k+1)) :
    ¬3*Nat.gcd n k∣n := by
  intro h
  have ht:=Nat.gcd_pos_of_pos_left k hn
  have H:=negative_gold_three_step ht hn h hd hM (cubic_index_two_nonzero_residues hn h)
  have hp : 2 ≤ 2^(Nat.gcd n k) := by
    calc 2=2^1 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) ht
  omega

theorem negative_gold_no_quadratic_index {n k d : ℕ} (hn : 0 < n)
    (hu : Nat.Coprime d (2^n-1)) (hM : 2^n-1∣d+(2^k+1)) :
    ¬2*Nat.gcd n k∣n := by
  let t:=Nat.gcd n k
  let q:=2^t
  have ht : 0 < t:=Nat.gcd_pos_of_pos_left k hn
  intro h
  have hD : 2*t∣n:=h
  have hk : t∣k:=Nat.gcd_dvd_right _ _
  have hpos : 0 < 2*t:=by omega
  have hR : t∣k%(2*t) := by
    have hh:=Nat.mod_add_div k (2*t)
    rw [show k%(2*t)=k-2*t*(k/(2*t)) by omega]
    exact Nat.dvd_sub hk ((dvd_mul_left t 2).trans (dvd_mul_right _ _))
  obtain ⟨u,huv⟩:=hR
  have hl:=Nat.mod_lt k hpos
  have hu1 : u < 2:=by
    by_contra! hh
    have H:=Nat.mul_le_mul_left t hh
    rw [Nat.mul_comm t 2] at H
    omega
  have hu0 : u≠0:=by
    intro hh
    have H : 2*t∣t:=Nat.dvd_gcd hD (Nat.dvd_of_mod_eq_zero (by rw [huv,hh,Nat.mul_zero]))
    have L:=Nat.le_of_dvd ht H
    omega
  have hr : k%(2*t)=t:=by rw [huv,show u=1 by omega,Nat.mul_one]
  have hq : 0 < q:=Nat.two_pow_pos _
  have hg : q+1∣2^(2*t)-1:=by
    refine ⟨q-1,?_⟩
    have hx : 2^(2*t)=q^2:=by dsimp [q];rw [←pow_mul,Nat.mul_comm t 2]
    obtain ⟨v,hv⟩ : ∃ v,q=v+1:=⟨q-1,by omega⟩
    rw [hx,hv,Nat.add_sub_cancel]
    have H : (v+1)^2=(v+1+1)*v+1:=by ring
    omega
  have hz : Nat.ModEq (q+1) (2^k) q := by
    apply Nat.ModEq.of_dvd hg
    have hh:=power_index_remainder (2*t) 1 k
    simpa only [Nat.ModEq,Nat.mul_one,hr] using hh
  have hkd : q+1∣2^k+1:=Nat.modEq_zero_iff_dvd.mp ((hz.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hmn:=hg.trans (subfield_mersenne_dvd hD)
  have hdd : q+1∣d := by
    have H:=Nat.dvd_sub (hmn.trans hM) hkd
    rwa [Nat.add_sub_cancel] at H
  have H:=Nat.dvd_gcd hdd hmn
  rw [hu.gcd_eq_one] at H
  have := Nat.le_of_dvd (by decide : 0 < 1) H
  omega

theorem negative_gold_smooth_index {n k d : ℕ} (hn : 0 < n) (he : Even n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4)
    (hM : 2^n-1∣d+(2^k+1)) (h5 : ¬25∣n) (h7 : ¬49∣n)
    (hpr : ∀ p : ℕ, Nat.Prime p → p∣n → p=2 ∨ p=3 ∨ p=5 ∨ p=7) : n∣k := by
  let t:=Nat.gcd n k
  obtain ⟨r,hr⟩ : t∣n:=Nat.gcd_dvd_left _ _
  by_contra hnk
  have hne : r≠1:=by
    intro hh
    rw [hh,Nat.mul_one] at hr
    apply hnk
    rw [hr]
    exact (Nat.gcd_dvd_right n k : t∣k)
  obtain ⟨p,hp,a,ha'⟩:=Nat.exists_prime_and_dvd hne
  have hpt : p*t∣n := ⟨a,by rw [hr,ha'];ring⟩
  have hpn : p∣n:=(dvd_mul_right _ _).trans hpt
  have hpe : 2∣n:=even_iff_two_dvd.mp he
  rcases hpr p hp hpn with h|h|h|h
  · subst p;exact negative_gold_no_quadratic_index hn hu hM hpt
  · subst p;exact negative_gold_no_cubic_index hn hd ha hM hpt
  · subst p
    have h10 : 10∣n:=(by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hpe hpn
    have hk:=negative_gold_multiple_10_index hn h10 hd hu ha hM
    have ht5 : 5∣t:=Nat.dvd_gcd hpn ((by decide : 5∣10).trans hk)
    exact h5 ((Nat.mul_dvd_mul_left 5 ht5).trans hpt)
  · subst p
    have h14 : 14∣n:=(by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd hpe hpn
    have hk:=negative_gold_multiple_14_index hn h14 hd hu ha hM
    have ht7 : 7∣t:=Nat.dvd_gcd hpn ((by decide : 7∣14).trans hk)
    exact h7 ((Nat.mul_dvd_mul_left 7 ht7).trans hpt)

end

end MathFleet.W23.A401119
