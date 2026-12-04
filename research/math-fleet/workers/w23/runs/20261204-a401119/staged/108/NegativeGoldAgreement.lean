import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativeGoldField
import Mathlib

namespace MathFleet.W23.A401119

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

open OMA.S_oeis_a401119

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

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

end

end MathFleet.W23.A401119
