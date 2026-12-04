import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

/-! Normalized six-point witnesses are exactly what excludes unit exponents in
even degree. The problem oeis-a401119 is attributed to @max-otc. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

def normalizedSixWitness (n d : ℕ) : Prop :=
  ∃ b : GaloisField 2 n, Nonempty (Fin 6 ↪ ↥(differenceFiber d (1 : GaloisField 2 n) b))

theorem normalized_fiber_parity {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (b : K) : (differenceFiber d (1 : K) b).ncard % 2 = 0 := by
  classical
  let S := differenceFiber d (1 : K) b
  let : Fintype S := Fintype.ofFinite _
  let f : Function.End S := fun x => ⟨(x : K) + 1, by
    change ((x : K) + 1 + 1) ^ d + ((x : K) + 1) ^ d = b
    rw [CharTwo.add_cancel_right, add_comm]
    exact x.property⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x
    apply Subtype.ext
    exact CharTwo.add_cancel_right (x : K) 1
  let : IsEmpty (Function.fixedPoints f) := ⟨by
    rintro ⟨x, hx⟩
    have e : (x : K) + 1 = (x : K) := congrArg Subtype.val hx
    exact one_ne_zero (add_left_cancel (e.trans (add_zero (x : K)).symm))⟩
  have he := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  rw [show Fintype.card (Function.fixedPoints f) = 0 from Fintype.card_eq_zero] at he
  change S.ncard % 2 = 0
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact he

theorem normalized_six_iff_large_fiber (n d : ℕ) :
    normalizedSixWitness n d ↔
      ∃ b : GaloisField 2 n, 6 ≤ (differenceFiber d (1 : GaloisField 2 n) b).ncard := by
  classical
  unfold normalizedSixWitness
  apply exists_congr
  intro b
  let S := differenceFiber d (1 : GaloisField 2 n) b
  let : Fintype S := Fintype.ofFinite _
  change Nonempty (Fin 6 ↪ S) ↔ 6 ≤ S.ncard
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem normalized_six_iff_gt_four (n d : ℕ) :
    normalizedSixWitness n d ↔ 4 < diffUnif n d := by
  rw [normalized_six_iff_large_fiber]
  constructor
  · rintro ⟨b, hb⟩
    exact lt_of_lt_of_le (by omega : 4 < (differenceFiber d 1 b).ncard)
      (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero)
  · intro h
    by_contra hnone
    push Not at hnone
    have hb (b : GaloisField 2 n) : (differenceFiber d 1 b).ncard ≤ 4 := by
      have he := normalized_fiber_parity d b
      have hs := hnone b
      omega
    have hle : diffUnif n d ≤ 4 := by
      rw [diffUnif_eq_normalized]
      apply csSup_le
      · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard, 0, rfl⟩
      · rintro z ⟨b, rfl⟩
        exact hb b
    omega

theorem unit_four_iff_no_normalized_six {n d : ℕ} (hn : 0 < n) (he : Even n)
    (hd : d ≠ 0) (hc : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ ¬ normalizedSixWitness n d := by
  rw [diffUnif_four_iff_le_four_of_coprime_even hn he hd hc, normalized_six_iff_gt_four]
  omega

noncomputable def canonicalOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)

def outsidersHaveSix (n : ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∀ d ∈ Finset.Icc 1 (2 ^ n - 2), Nat.gcd d (2 ^ n - 1) = 1 →
    orbit n d ∉ T → normalizedSixWitness n d

theorem outsiders_have_six_iff_subset {n : ℕ} (hn : 0 < n) (he : Even n)
    (T : Finset (Finset ℕ)) : outsidersHaveSix n T ↔ canonicalOrbitFamily n ⊆ T := by
  classical
  constructor
  · rintro h z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hr, hc, hv⟩ := Finset.mem_filter.mp hd
    have hpos := (Finset.mem_Icc.mp hr).1
    by_contra hout
    exact (unit_four_iff_no_normalized_six hn he (by omega) hc).mp hv (h d hr hc hout)
  · intro h d hr hc hout
    by_contra hbad
    have hpos := (Finset.mem_Icc.mp hr).1
    have hv := (unit_four_iff_no_normalized_six hn he (by omega) hc).mpr hbad
    exact hout (h (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hr, hc, hv⟩, rfl⟩))

theorem canonical_count_iff_outsiders {n : ℕ} (hn : 0 < n) (he : Even n)
    (T : Finset (Finset ℕ)) (hT : T ⊆ canonicalOrbitFamily n) :
    a n = T.card ↔ outsidersHaveSix n T := by
  rw [outsiders_have_six_iff_subset hn he]
  change (canonicalOrbitFamily n).card = T.card ↔ _
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le hT h.le).ge
  · intro h
    exact congrArg Finset.card (Finset.Subset.antisymm h hT)

end MathFleet.W23.A401119
