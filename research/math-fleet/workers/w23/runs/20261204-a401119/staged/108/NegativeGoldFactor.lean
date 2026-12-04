import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativeGoldField
import FleetResearch.W23.A401119.NegativeGoldAgreement
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open scoped BigOperators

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

end

end MathFleet.W23.A401119
