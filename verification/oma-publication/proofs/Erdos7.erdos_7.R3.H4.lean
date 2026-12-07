import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat

/-!
Theorem 3.2 of Harrington, Sun and Wong, *Covering systems with odd moduli*
(https://arxiv.org/abs/2104.00602), constructs an odd covering from the fiber
families in this reduction step. We use the first nonzero base-p digit up to
a finite cutoff and a fresh prime for the remaining integers. The construction
assigns one residue to each modulus using its unique p-free core.
-/

namespace OMA.CoverArithmetic

/-- A positive power of a prime cannot be absorbed into a core coprime to it. -/
theorem core_eq_of_prime_pow_mul_eq {p e f m n : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n)
    (h : p ^ e * m = p ^ f * n) : e = f ∧ m = n := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ f =>
      apply False.elim (hm ?_)
      refine ⟨p ^ f * n, ?_⟩
      simpa [pow_succ', Nat.mul_assoc] using h
  | succ e ih =>
    cases f with
    | zero =>
      apply False.elim (hn ?_)
      refine ⟨p ^ e * m, ?_⟩
      simpa [pow_succ', Nat.mul_assoc] using h.symm
    | succ f =>
      have h' : p * (p ^ e * m) = p * (p ^ f * n) := by
        simpa only [pow_succ', Nat.mul_assoc] using h
      obtain ⟨hef, hmn⟩ := ih (Nat.mul_left_cancel hp.pos h')
      exact ⟨congrArg Nat.succ hef, hmn⟩

/-- Choose a fresh odd prime above the lifting prime and every previously used core. -/
theorem exists_fresh_odd_prime (p : ℕ) (S : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ p < q ∧ ∀ m ∈ S, m < q := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max p (S.sup id) + 3)
  have hp := Nat.le_max_left p (S.sup id)
  have hs := Nat.le_max_right p (S.sup id)
  refine ⟨q, hprime, hprime.odd_of_ne_two (by omega), by omega, ?_⟩
  intro m hm
  have hle : m ≤ S.sup id := Finset.le_sup (f := id) hm
  omega

/-- Lifting an admissible odd modulus by an odd prime power preserves its conditions. -/
theorem lifted_modulus {p m : ℕ} (hp : Odd p) (hm : Odd m)
    (h1 : 1 < m) (e : ℕ) : Odd (p ^ e * m) ∧ 1 < p ^ e * m := by
  refine ⟨hp.pow.mul hm, h1.trans_le ?_⟩
  obtain ⟨k, hk⟩ := hp
  have hpos : 0 < p := by omega
  simpa using Nat.mul_le_mul_right m (Nat.pow_pos hpos (n := e))

theorem modulus_bound {p e m q : ℕ} (hp : 0 < p) (he : e ≤ q)
    (hm : m ≤ q) : p ^ e * m ≤ p ^ q * q :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hp he) hm

end OMA.CoverArithmetic

namespace W03Covering

lemma digit_or_power_dvd (p N : ℕ) (hp : 0 < p) (z : ℤ) :
    ((p ^ N : ℕ) : ℤ) ∣ z ∨
      ∃ i : ℕ, i < N ∧ ∃ ξ : Fin p, 1 ≤ ξ.val ∧
        ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (ξ.val : ℤ) * ((p ^ i : ℕ) : ℤ) := by
  have hpz : (0 : ℤ) < p := by omega
  induction N with
  | zero => exact Or.inl (by simp)
  | succ N ih =>
    rcases ih with hN | ⟨i, hi, ξ, hξ, hdiv⟩
    · obtain ⟨t, ht⟩ := hN
      by_cases hpt : (p : ℤ) ∣ t
      · obtain ⟨u, hu⟩ := hpt
        apply Or.inl
        refine ⟨u, ?_⟩
        rw [ht, hu]
        simp only [pow_succ, Nat.cast_mul, mul_assoc]
      · have hr0 : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (ne_of_gt hpz)
        have hrlt : t % (p : ℤ) < p := Int.emod_lt_of_pos t hpz
        have hrne : t % (p : ℤ) ≠ 0 := by
          intro h
          exact hpt (Int.dvd_iff_emod_eq_zero.mpr h)
        let ξ : Fin p := ⟨(t % (p : ℤ)).toNat, by omega⟩
        have hξz : (ξ.val : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hr0
        have hξpos : 1 ≤ ξ.val := by dsimp [ξ]; omega
        apply Or.inr
        refine ⟨N, Nat.lt_succ_self N, ξ, hξpos, ?_⟩
        obtain ⟨u, hu⟩ := Int.dvd_self_sub_emod (x := t) (m := (p : ℤ))
        refine ⟨u, ?_⟩
        rw [ht, hξz]
        calc
          ((p ^ N : ℕ) : ℤ) * t - (t % (p : ℤ)) * ((p ^ N : ℕ) : ℤ) =
              ((p ^ N : ℕ) : ℤ) * (t - t % (p : ℤ)) := by ring
          _ = ((p ^ (N + 1) : ℕ) : ℤ) * u := by
            rw [hu]
            simp only [pow_succ, Nat.cast_mul, mul_assoc]
    · exact Or.inr ⟨i, Nat.lt_trans hi (Nat.lt_succ_self N), ξ, hξ, hdiv⟩

end W03Covering

namespace OMA.Covering

def crtResidue (n m : ℕ) (a b : ℤ) : ℤ :=
  a + (n : ℤ) * Nat.gcdA n m * (b - a)

theorem crtCover {n m : ℕ} (cop : n.Coprime m) {a b z : ℤ}
    (ha : (n : ℤ) ∣ z - a) (hb : (m : ℤ) ∣ z - b) :
    ((n * m : ℕ) : ℤ) ∣ z - crtResidue n m a b := by
  have hInv : (n : ℤ) * Nat.gcdA n m ≡ 1 [ZMOD (m : ℤ)] := by
    simpa [cop.gcd_eq_one] using Int.gcd_a_modEq n m
  have hr₁ : crtResidue n m a b ≡ a [ZMOD (n : ℤ)] := by
    simp [crtResidue, mul_assoc]
  have hr₂ : crtResidue n m a b ≡ b [ZMOD (m : ℤ)] := by
    simpa [crtResidue] using (hInv.mul_right (b - a)).add_left a
  have h := (Int.modEq_and_modEq_iff_modEq_mul (m := (n : ℤ)) (n := (m : ℤ))
    (by simpa using cop)).mp ⟨hr₁.trans (Int.modEq_of_dvd ha), hr₂.trans (Int.modEq_of_dvd hb)⟩
  simpa using h.dvd

end OMA.Covering

namespace OMA.Covering

theorem residueLabels {p : ℕ} (B : Finset (ℕ × ℤ)) (L : Fin p → Finset (ℕ × ℤ))
    (hB : ∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d)
    (hL : ∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d) :
    ∃ base : ℕ → ℤ, ∃ lifted : ℕ → ℕ × ℤ,
      (∀ c ∈ B, base c.1 = c.2) ∧
      (∀ ξ : Fin p, ∀ c ∈ L ξ, lifted c.1 = (ξ.val, c.2)) := by
  classical
  let f : B → ℕ := fun u => u.val.1
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (hB _ u.property _ v.property huv)
  let T := {t : Fin p × (ℕ × ℤ) // t.2 ∈ L t.1}
  let g : T → ℕ := fun u => u.val.2.1
  have hg : Function.Injective g := by
    intro u v huv
    obtain ⟨hi, hc⟩ := hL _ _ _ u.property _ v.property huv
    exact Subtype.ext (Prod.ext hi hc)
  let b : B → ℤ := fun u => u.val.2
  let l : T → ℕ × ℤ := fun u => (u.val.1.val, u.val.2.2)
  refine ⟨Function.extend f b (fun _ => 0), Function.extend g l (fun _ => (0, 0)), ?_, ?_⟩
  · intro c hc
    exact hf.extend_apply b _ ⟨c, hc⟩
  · intro ξ c hc
    exact hg.extend_apply l _ ⟨(ξ, c), hc⟩

theorem residueAssignment {p : ℕ}
    (hinj : ∀ {e f m n : ℕ}, ¬p ∣ m → ¬p ∣ n →
      p^e*m = p^f*n → e=f ∧ m=n) (R : ℕ → ℕ → ℤ) :
    ∃ a : ℕ → ℤ, ∀ e m : ℕ, ¬p ∣ m → a (p^e*m) = R e m := by
  classical
  let T := {t : ℕ × ℕ // ¬p ∣ t.2}
  let f : T → ℕ := fun u => p^u.val.1*u.val.2
  let v : T → ℤ := fun u => R u.val.1 u.val.2
  have hf : Function.Injective f := by
    intro u w h
    obtain ⟨h₁, h₂⟩ := hinj u.property w.property h
    exact Subtype.ext (Prod.ext h₁ h₂)
  refine ⟨Function.extend f v (fun _ => 0), ?_⟩
  intro e m hm
  exact hf.extend_apply v _ ⟨(e, m), hm⟩

end OMA.Covering

namespace OMA.Covering

/-- At high divisibility take the index of the terminal class from the residue modulo q. -/
theorem terminalIndex {p q : ℕ} (hq : 0 < q) (z : ℤ)
    (hz : ((p ^ (q - 1) : ℕ) : ℤ) ∣ z) :
    ∃ i : ℕ, i < q ∧ ((p ^ i : ℕ) : ℤ) ∣ z - 0 ∧ (q : ℤ) ∣ z - (i : ℤ) := by
  obtain ⟨i, hi, hmod⟩ := Int.existsUnique_equiv_nat z (b := (q : ℤ)) (by exact_mod_cast hq)
  have hi' : i < q := by exact_mod_cast hi
  have hpow : p ^ i ∣ p ^ (q - 1) := pow_dvd_pow p (by omega)
  have hpow' : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (q - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
  exact ⟨i, hi', by simpa using hpow'.trans hz, hmod.dvd⟩

end OMA.Covering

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

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  intro p fiber
  obtain ⟨B, L, hp, hp3, hb, hl, cover, ub, ul⟩ := fiber
  exact OMA.Covering.finiteCover B L hp hp3 hb hl cover ub ul
