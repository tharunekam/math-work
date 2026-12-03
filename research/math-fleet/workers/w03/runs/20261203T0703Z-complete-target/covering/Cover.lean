import Arithmetic
import CRT
import Labels
import Digit
import Terminal
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.Covering

open OMA.CoverArithmetic

/-- The mixed moduli are indexed by their exponent of p and their remaining core.
The residue at a lifted core combines its branch digit and its old residue. -/
private def branchResidue (p q : ℕ) (base : ℕ → ℤ) (lifted : ℕ → ℕ × ℤ)
    (e m : ℕ) : ℤ :=
  if m = q then crtResidue (p ^ e) q 0 e
  else if m = 1 then (p ^ (e - 1) : ℕ)
  else if e = 0 then base m
  else crtResidue (p ^ e) m ((lifted m).1 * ((p ^ (e - 1) : ℕ) : ℤ)) (lifted m).2

theorem finiteCover {p : ℕ} (B : Finset (ℕ × ℤ)) (L : Fin p → Finset (ℕ × ℤ))
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hb : ∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1)
    (hl : ∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1)
    (cover : ∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
      (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨ ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2)
    (ub : ∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d)
    (ul : ∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d) :
    ∃ S : Finset ℕ, ∃ a : ℕ → ℤ, (∀ d ∈ S, 1 < d ∧ Odd d) ∧
      ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - a d := by
  classical
  let cores := B.image Prod.fst ∪ Finset.univ.biUnion (fun ξ : Fin p => (L ξ).image Prod.fst)
  obtain ⟨q, hq, oddq, hpq, fresh⟩ := exists_fresh_odd_prime p cores
  have base_lt {c : ℕ × ℤ} (hc : c ∈ B) : c.1 < q :=
    fresh _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
  have lift_lt {ξ : Fin p} {c : ℕ × ℤ} (hc : c ∈ L ξ) : c.1 < q :=
    fresh _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨ξ, Finset.mem_univ _, Finset.mem_image_of_mem _ hc⟩))
  have hfree : ¬ p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
  have oddp := hp.odd_of_ne_two (by omega)
  obtain ⟨base, lifted, hbase, hlifted⟩ := residueLabels B L ub ul
  let R := branchResidue p q base lifted
  obtain ⟨a, ha⟩ := residueAssignment (p := p) (core_eq_of_prime_pow_mul_eq hp) R
  let S := (Finset.Icc 2 (p ^ q * q)).filter Odd
  refine ⟨S, a, ?_, ?_⟩
  · intro d hd
    obtain ⟨hi, ho⟩ := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp hi).1, ho⟩
  · intro z
    have useClass (e m : ℕ) (he : e ≤ q) (hm : m ≤ q) (hpm : ¬ p ∣ m)
        (hg : 1 < p ^ e * m) (ho : Odd (p ^ e * m))
        (hz : ((p ^ e * m : ℕ) : ℤ) ∣ z - R e m) :
        ∃ d ∈ S, (d : ℤ) ∣ z - a d := by
      refine ⟨p ^ e * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hg, modulus_bound hp.pos he hm⟩, ho⟩, ?_⟩
      rwa [ha e m hpm]
    rcases W03Covering.digit_or_power_dvd p (q-1) hp.pos z with hdeep | ⟨i, hi, ξ, hξ, hnum⟩
    · obtain ⟨i, hi, hpz, hqz⟩ := terminalIndex hq.pos z hdeep
      obtain ⟨ho, hg⟩ := lifted_modulus oddp oddq hq.one_lt i
      apply useClass i q hi.le le_rfl hfree hg ho
      simpa [R, branchResidue] using crtCover ((hp.coprime_iff_not_dvd.mpr hfree).pow_left i) hpz hqz
    · have hiq : i+1 ≤ q := by omega
      by_cases hone : ξ.val = 1
      · have hlarge : 1 < p ^ (i + 1) := by
          rw [pow_succ']
          exact (by omega : 1 < p).trans_le
            (by simpa using Nat.mul_le_mul_left p (Nat.pow_pos hp.pos (n := i)))
        apply useClass (i+1) 1 hiq (by omega) hp.not_dvd_one
          (by simpa using hlarge) (by simpa using (oddp.pow : Odd (p^(i+1))))
        simpa [R, branchResidue, show (1 : ℕ) ≠ q by omega, hone] using hnum
      · rcases cover ξ (by omega) z with ⟨c, hc, hz⟩ | ⟨c, hc, hz⟩
        · obtain ⟨hg, ho, hpm⟩ := hb c hc
          have hlt := base_lt hc
          apply useClass 0 c.1 (Nat.zero_le _) hlt.le hpm (by simpa using hg) (by simpa using ho)
          simp only [R, branchResidue, if_neg hlt.ne, if_neg (ne_of_gt hg), if_true, hbase c hc]
          simpa using hz
        · obtain ⟨hg, ho, hpm⟩ := hl ξ c hc
          have hlt := lift_lt hc
          obtain ⟨ho', hg'⟩ := lifted_modulus oddp ho hg (i+1)
          apply useClass (i+1) c.1 hiq hlt.le hpm hg' ho'
          have hcvr := crtCover ((hp.coprime_iff_not_dvd.mpr hpm).pow_left (i+1)) hnum hz
          simp only [R, branchResidue, if_neg hlt.ne, if_neg (ne_of_gt hg),
            if_neg (Nat.succ_ne_zero i), hlifted ξ c hc, Nat.add_sub_cancel]
          exact hcvr

end OMA.Covering
