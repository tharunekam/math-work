import Mathlib

open scoped Classical

namespace MathFleet.W28

/-- The third exponent is a multiple of the order in the quotient by the first two bases;
    this also bounds the number of possible positive third exponents. -/
theorem quotient_exponent_count
    (G : Type) [CommGroup G] (H : Subgroup G) (a b r : G)
    (ha : a ∈ H) (hb : b ∈ H) :
    (∀ T B c : ℕ, a ^ T * b ^ B * r ^ c = 1 →
      orderOf (QuotientGroup.mk' H r) ∣ c) ∧
    (∀ C : ℕ, 0 < orderOf (QuotientGroup.mk' H r) →
      ((Finset.Ioc 0 C).filter (fun c : ℕ =>
        ∃ T B : ℕ, a ^ T * b ^ B * r ^ c = 1)).card ≤
          C / orderOf (QuotientGroup.mk' H r)) := by
  classical
  let f := QuotientGroup.mk' H
  let t := orderOf (f r)
  have ha' : f a = 1 := (QuotientGroup.eq_one_iff a).2 ha
  have hb' : f b = 1 := (QuotientGroup.eq_one_iff b).2 hb
  have hdiv (T B c : ℕ) (h : a ^ T * b ^ B * r ^ c = 1) : t ∣ c := by
    apply orderOf_dvd_of_pow_eq_one
    have hh := congrArg (fun x : G => f x) h
    simpa only [map_mul, map_pow, map_one, ha', hb', one_pow, one_mul] using hh
  constructor
  · exact hdiv
  · intro C ht
    let s := (Finset.Ioc 0 C).filter (fun c : ℕ =>
      ∃ T B : ℕ, a ^ T * b ^ B * r ^ c = 1)
    change s.card ≤ C / t
    have hs (c : ℕ) (hc : c ∈ s) : t ∣ c := by
      obtain ⟨_, T, B, hh⟩ := Finset.mem_filter.mp hc
      exact hdiv T B c hh
    have hcount : s.card ≤ (Finset.Ioc 0 (C / t)).card := by
      refine Finset.card_le_card_of_injOn (fun c => c / t) ?_ ?_
      · intro c hc
        have hc' : c ∈ s := hc
        have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hc').1
        have heq : c / t * t = c := Nat.div_mul_cancel (hs c hc')
        have hpos : 0 < c / t := by
          apply Nat.pos_of_ne_zero
          intro hz
          rw [hz, zero_mul] at heq
          exact (ne_of_gt hi.1) heq.symm
        exact Finset.mem_Ioc.mpr ⟨hpos, Nat.div_le_div_right hi.2⟩
      · intro c hc d hd hcd
        have hc' : c ∈ s := hc
        have hd' : d ∈ s := hd
        change c / t = d / t at hcd
        calc
          c = c / t * t := (Nat.div_mul_cancel (hs c hc')).symm
          _ = d / t * t := by rw [hcd]
          _ = d := Nat.div_mul_cancel (hs d hd')
    simpa only [Nat.card_Ioc, Nat.sub_zero] using hcount

end MathFleet.W28
