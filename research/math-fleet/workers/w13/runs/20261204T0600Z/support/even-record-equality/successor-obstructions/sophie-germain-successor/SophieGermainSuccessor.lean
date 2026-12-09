import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13SophieGermainSuccessor

/-- Pairing body from the previously archived W13 shift certificate. -/
theorem paired {m d : ℕ} (hd : d ∣ m) (hs : d ^ 2 < m) :
    2 * d.divisors.card ≤ m.divisors.card := by
  have hm : m ≠ 0 := by omega
  let s := d.divisors
  have hdiv : ∀ a ∈ s, a ∣ m := by
    intro a ha
    exact ((Nat.mem_divisors.mp ha).1).trans hd
  have hbound : ∀ a ∈ s, a ≤ d := by
    intro a ha
    have h := Nat.mem_divisors.mp ha
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1
  have hdis : Disjoint s (s.image fun a => m / a) := by
    apply Finset.disjoint_left.mpr
    intro a ha hcomp
    rcases Finset.mem_image.mp hcomp with ⟨b, hb, rfl⟩
    have hlarge : d < m / b := by
      apply (Nat.lt_div_iff_mul_lt' (hdiv b hb) d).mpr
      calc
        b * d ≤ d * d := Nat.mul_le_mul_right d (hbound b hb)
        _ < m := by simpa [pow_two] using hs
    exact (Nat.not_le_of_gt hlarge) (hbound (m / b) ha)
  have hsub : s ∪ s.image (fun a => m / a) ⊆ m.divisors := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Nat.mem_divisors.mpr ⟨hdiv a ha, hm⟩
    · rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv b hb), hm⟩
  have hc : (s.image fun a => m / a).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm (hdiv a ha) (hdiv b hb)).mp hab
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hc] at h
  change 2 * s.card ≤ m.divisors.card
  omega

/-- Coprime groups give fourfold packing. -/
theorem fourfold {u v d e : ℕ} (h : u.Coprime v) (hd : d ∣ u) (he : e ∣ v)
    (hs : d ^ 2 < u) (ht : e ^ 2 < v) :
    4 * (d * e).divisors.card ≤ (u * v).divisors.card := by
  have hde : d.Coprime e := (h.of_dvd_left hd).of_dvd_right he
  rw [hde.card_divisors_mul, h.card_divisors_mul]
  have h1 := paired hd hs
  have h2 := paired he ht
  calc
    4 * (d.divisors.card * e.divisors.card) =
        (2 * d.divisors.card) * (2 * e.divisors.card) := by ring
    _ ≤ u.divisors.card * v.divisors.card := Nat.mul_le_mul h1 h2

/-- Nontruncated form of the Sophie Germain factorization. -/
theorem sophie_factor {u a b : ℕ} (ha : a + 2*u = 2*u^2+1)
    (hb : b = 2*u^2+2*u+1) : a*b = 4*u^4+1 := by
  have hplus : b = a+4*u := by omega
  rw [hplus]
  have hsq := congrArg (fun x : ℕ => x^2) ha
  nlinarith [hsq]

/-- The two factors are coprime, even without a parity hypothesis on u. -/
theorem sophie_coprime {u a b : ℕ} (ha : a + 2*u = 2*u^2+1)
    (hb : b = 2*u^2+2*u+1) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hdiff : b-a = 4*u := by omega
  have hprod : p ∣ 4*u := by
    rw [← hdiff]
    exact Nat.dvd_sub hpb hpa
  rcases hp.dvd_mul.mp hprod with hp4 | hpu
  · have hp2 : p ∣ 2 := by
      have hf : (4 : ℕ) = 2*2 := by decide
      rw [hf] at hp4
      exact (hp.dvd_mul.mp hp4).elim id id
    have heq : p=2 := le_antisymm (Nat.le_of_dvd (by decide) hp2) hp.two_le
    subst p
    omega
  · have hpu2 : p ∣ 2*u^2 := by
      simpa [pow_two] using Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hpu u) 2
    have hpu' : p ∣ 2*u := Nat.dvd_mul_left_of_dvd hpu 2
    have hsum : p ∣ 2*u^2+1 := by
      rw [← ha]
      exact dvd_add hpa hpu'
    have hone : p ∣ 1 := by simpa using Nat.dvd_sub hsum hpu2
    have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hone
    omega

/-- A genuine successor obstruction, conditional on the explicitly split divisors. -/
theorem successor_excess {q u a b d e n k : ℕ}
    (ha : a + 2*u = 2*u^2+1) (hb : b = 2*u^2+2*u+1)
    (hq : q.Coprime b) (hqpos : 0 < q) (hk : q < k) (hn : n = 4*q*u^4+k)
    (hd : d ∣ q*a) (he : e ∣ b) (hs : d^2 < q*a) (ht : e^2 < b)
    (hbudget : k-q+2 < 4*(d*e).divisors.card) :
    ∃ m : ℕ, 4*q*u^4 < m ∧ m < n ∧ n+2 < m+m.divisors.card := by
  have hf := sophie_factor ha hb
  have hc : (q*a).Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpb
    rcases hp.dvd_mul.mp hpm with hpq | hpa
    · exact (hp.coprime_iff_not_dvd.mp (hq.of_dvd_left hpq)) hpb
    · exact (hp.coprime_iff_not_dvd.mp ((sophie_coprime ha hb).of_dvd_left hpa)) hpb
  have hl := fourfold hc hd he hs ht
  have hm : q*a*b = 4*q*u^4+q := by
    calc
      q*a*b = q*(a*b) := by ring
      _ = q*(4*u^4+1) := by rw [hf]
      _ = 4*q*u^4+q := by ring
  rw [hm] at hl
  refine ⟨4*q*u^4+q, ?_, ?_, ?_⟩ <;> omega

/-- Exact reduced progression arithmetic, not a proof of seed primality. -/
theorem residue_witnesses :
    (10671263697533255041 : ℕ).Coprime 14249952072804127680 ∧
    (332*(19*10671263697533255041)^4+148 : ℕ) % 14249952072804127680 = 11600312724381981600 ∧
    (11600312724381981600 : ℕ) % 360360 = 0 ∧
    (11600312724381981600 : ℕ) % 17 = 14 ∧
    (11600312724381981600 : ℕ) % 64 = 32 ∧
    (145022995 : ℕ)*17 = 2465390915 ∧
    (281420353080811680961 : ℕ) = 10671263697533255041+19*14249952072804127680 := by decide

#print axioms paired
#print axioms fourfold
#print axioms sophie_factor
#print axioms sophie_coprime
#print axioms successor_excess
#print axioms residue_witnesses
end W13SophieGermainSuccessor
