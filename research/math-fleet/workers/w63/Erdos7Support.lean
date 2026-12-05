import FormalConjectures.ErdosProblems.«7»

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Obstructions for distinct covering systems

Local prime fibres require distinct compatible classes. A family consisting only
of powers of pairwise coprime bases leaves an integer uncovered.
-/

namespace Erdos7Research

/-- Membership in one of the registered residue classes, expressed by subtraction. -/
theorem covered (C : CoveringSystem ℤ) (z : ℤ) :
    ∃ i, z - C.residue i ∈ C.moduli i := by
  classical
  have hz : z ∈ ⋃ i, C.coset i := by simp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨a, ha, b, hb, hab⟩ := hi
  have har : a = C.residue i := ha
  refine ⟨i, ?_⟩
  have heq : z - C.residue i = b := by rw [← hab, har]; ring
  rwa [heq]

/-- If both the full period and a coprime multiple of the shorter step belong
to an ideal, the shorter step itself belongs to it. -/
theorem step_mem_of_coprime (I : Ideal ℤ) (s : ℤ) {p d : ℕ}
    (hcop : p.Coprime d) (hp : (p : ℤ) * s ∈ I) (hd : (d : ℤ) * s ∈ I) :
    s ∈ I := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h := I.add_mem (I.mul_mem_left u hp) (I.mul_mem_left v hd)
  have heq : u * ((p : ℤ) * s) + v * ((d : ℤ) * s) = s := by
    calc
      _ = (u * p + v * d) * s := by ring
      _ = s := by rw [huv, one_mul]
  rwa [heq] at h

/-- In a fibre of prime size, each covering class whose modulus does not
contain the step can meet at most one of the lifts. -/
theorem distinct_lifts (I : Ideal ℤ) (x r s : ℤ) {p a b : ℕ}
    (hp : p.Prime) (hab : a < b) (hbp : b < p)
    (hperiod : (p : ℤ) * s ∈ I) (hstep : s ∉ I)
    (ha : x + (a : ℤ) * s - r ∈ I) (hb : x + (b : ℤ) * s - r ∈ I) : False := by
  have hdpos : 0 < b - a := Nat.sub_pos_of_lt hab
  have hdlt : b - a < p := lt_of_le_of_lt (Nat.sub_le _ _) hbp
  have hcop : p.Coprime (b - a) :=
    hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hdpos h).not_gt hdlt)
  apply hstep
  apply step_mem_of_coprime I s hcop hperiod
  have h := I.sub_mem hb ha
  have heq : (x + (b : ℤ) * s - r) - (x + (a : ℤ) * s - r) =
      ((b - a : ℕ) : ℤ) * s := by
    rw [Nat.cast_sub hab.le]
    ring
  rwa [heq] at h

/-- A point missed by all classes invariant under translation by s forces
p distinct, locally compatible classes when p*s is a common period. -/
theorem prime_fibre_embedding (C : CoveringSystem ℤ) (x s : ℤ) {p : ℕ}
    (hp : p.Prime) (hperiod : ∀ i, (p : ℤ) * s ∈ C.moduli i)
    (hmiss : ∀ i, s ∈ C.moduli i → x - C.residue i ∉ C.moduli i) :
    ∃ f : Fin p → C.ι, Function.Injective f ∧
      ∀ a, s ∉ C.moduli (f a) ∧
        x + (a.val : ℤ) * s - C.residue (f a) ∈ C.moduli (f a) := by
  classical
  choose f hf using fun a : Fin p => covered C (x + (a.val : ℤ) * s)
  have hs (a : Fin p) : s ∉ C.moduli (f a) := by
    intro ha
    apply hmiss (f a) ha
    have h := (C.moduli (f a)).sub_mem (hf a) ((C.moduli (f a)).mul_mem_left (a.val : ℤ) ha)
    have heq : x + (a.val : ℤ) * s - C.residue (f a) - (a.val : ℤ) * s =
        x - C.residue (f a) := by ring
    rwa [heq] at h
  have separate (a b : Fin p) (hlt : a.val < b.val) (heq : f a = f b) : False := by
    have ha := hf a
    rw [heq] at ha
    exact distinct_lifts (C.moduli (f b)) x (C.residue (f b)) s hp hlt b.isLt
      (hperiod (f b)) (hs b) ha (hf b)
  refine ⟨f, ?_, fun a => ⟨hs a, hf a⟩⟩
  intro a b h
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact (separate a b hlt h).elim
  · exact Fin.ext heq
  · exact (separate b a hgt h.symm).elim

#print axioms covered
#print axioms step_mem_of_coprime
#print axioms distinct_lifts
#print axioms prime_fibre_embedding

end Erdos7Research

namespace Erdos7Research

/-- Avoid one integer residue class at each successive power of the same base. -/
theorem avoidTower {p : ℕ} (hp : 2 ≤ p) (a : ℕ → ℤ) (e : ℕ) :
    ∃ u : ℕ, u < p ^ e ∧ ∀ k < e,
      ¬ Int.ModEq (↑(p ^ (k + 1)) : ℤ) (u : ℤ) (a k) := by
  induction e with
  | zero => exact ⟨0, by simp, by intro k hk; omega⟩
  | succ e ih =>
    obtain ⟨u, hu, havoid⟩ := ih
    have hpos : 0 < p ^ e := pow_pos (by omega) _
    have hu₁ : u + p ^ e < p ^ (e + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (p ^ e) hp]
    have hu₀ : u < p ^ (e + 1) := by omega
    have hstep : ∃ v : ℕ, v < p ^ (e + 1) ∧ Nat.ModEq (p ^ e) v u ∧
        ¬ Int.ModEq (↑(p ^ (e + 1)) : ℤ) (v : ℤ) (a e) := by
      by_cases h : Int.ModEq (↑(p ^ (e + 1)) : ℤ) (u : ℤ) (a e)
      · refine ⟨u + p ^ e, hu₁, Nat.add_modEq_right, ?_⟩
        intro hv
        have hsame : Nat.ModEq (p ^ (e + 1)) (u + p ^ e) u :=
          Int.natCast_modEq_iff.mp (hv.trans h.symm)
        have heq := hsame.eq_of_lt_of_lt hu₁ hu₀
        omega
      · exact ⟨u, hu₀, Nat.ModEq.refl _, h⟩
    obtain ⟨v, hv, hvu, hnew⟩ := hstep
    refine ⟨v, hv, ?_⟩
    intro k hk
    by_cases heq : k = e
    · simpa [heq] using hnew
    · have hk' : k < e := by omega
      have hreduce : Nat.ModEq (p ^ (k + 1)) v u :=
        Nat.ModEq.of_dvd (pow_dvd_pow p (by omega)) hvu
      intro hhit
      exact havoid k hk' ((Int.natCast_modEq_iff.mpr hreduce).symm.trans hhit)

/-- Simultaneously avoid a class at every level of each of finitely many coprime towers.
Taking the bases to be distinct primes gives an integer missed by every prime-power class. -/
theorem avoidCoprimeTowers (s : Finset ℕ) (height : ℕ → ℕ) (a : ℕ → ℕ → ℤ)
    (hlarge : ∀ p ∈ s, 2 ≤ p)
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) :
    ∃ x : ℤ, ∀ p ∈ s, ∀ k < height p,
      ¬ Int.ModEq (↑(p ^ (k + 1)) : ℤ) x (a p k) := by
  classical
  let y (p : ℕ) : ℕ :=
    if h : p ∈ s then (avoidTower (hlarge p h) (a p) (height p)).choose else 0
  have hy (p : ℕ) (hp : p ∈ s) (k : ℕ) (hk : k < height p) :
      ¬ Int.ModEq (↑(p ^ (k + 1)) : ℤ) ((y p : ℕ) : ℤ) (a p k) := by
    dsimp only [y]
    rw [dif_pos hp]
    exact (avoidTower (hlarge p hp) (a p) (height p)).choose_spec.2 k hk
  let m (p : ℕ) : ℕ := p ^ height p
  have hn (p : ℕ) (hp : p ∈ s) : m p ≠ 0 := by
    have h := hlarge p hp
    exact pow_ne_zero _ (by omega)
  have hc : (s : Set ℕ).Pairwise (fun p q => (m p).Coprime (m q)) := by
    intro p hp q hq hpq
    exact ((hcop hp hq hpq).pow_left (height p)).pow_right (height q)
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset y m s hn hc
  refine ⟨(x : ℤ), ?_⟩
  intro p hp k hk hhit
  have hxy : Nat.ModEq (p ^ (k + 1)) x (y p) :=
    Nat.ModEq.of_dvd (pow_dvd_pow p (by omega)) (hx p hp)
  exact hy p hp k hk ((Int.natCast_modEq_iff.mpr hxy).symm.trans hhit)

#print axioms avoidTower
#print axioms avoidCoprimeTowers

end Erdos7Research

namespace Erdos7Research

/-- A strict covering system of the integers cannot consist entirely of
positive powers of primes. The residues are those of the upstream structure. -/
theorem not_all_prime_power_moduli (C : StrictCoveringSystem ℤ) :
    ¬ ∀ i, ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ,
      C.moduli i = Ideal.span {((p ^ (k + 1) : ℕ) : ℤ)} := by
  classical
  intro hall
  let _ : Fintype C.ι := C.fintypeIndex
  choose base hprime exp heq using hall
  let primes : Finset ℕ := Finset.univ.image base
  let height : ℕ := Finset.univ.sup (fun i => exp i + 1)
  have hbase (i : C.ι) : base i ∈ primes := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hpr (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  have hc : (primes : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hne
  let modulus (p k : ℕ) : Ideal ℤ := Ideal.span {((p ^ (k + 1) : ℕ) : ℤ)}
  let residue (p k : ℕ) : ℤ :=
    if h : ∃ i, C.moduli i = modulus p k then C.residue h.choose else 0
  obtain ⟨x, hx⟩ := avoidCoprimeTowers primes (fun _ => height) residue
    (fun p hp => (hpr p hp).two_le) hc
  obtain ⟨i, hi⟩ := covered C.toCoveringSystem x
  have hslot : ∃ j, C.moduli j = modulus (base i) (exp i) := ⟨i, heq i⟩
  have hsame : hslot.choose = i := C.injective_moduli (hslot.choose_spec.trans (heq i).symm)
  have hres : residue (base i) (exp i) = C.residue i := by
    dsimp only [residue]
    rw [dif_pos hslot, hsame]
  have hheight : exp i < height :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun j => exp j + 1) (Finset.mem_univ i))
  apply hx (base i) (hbase i) (exp i) hheight
  rw [hres, Int.modEq_iff_dvd]
  have hneg : C.residue i - x ∈ C.moduli i := by
    simpa only [neg_sub] using (C.moduli i).neg_mem hi
  rw [heq i] at hneg
  exact Ideal.mem_span_singleton.mp hneg

#print axioms not_all_prime_power_moduli

end Erdos7Research

namespace Erdos7Research

/-- A nonzero proper ideal of the integers has a natural generator greater than one. -/
theorem positive_modulus (I : Ideal ℤ) (hzero : I ≠ ⊥) (hunit : I ≠ ⊤) :
    ∃ n : ℕ, 2 ≤ n ∧ I = Ideal.span {(n : ℤ)} := by
  classical
  let g := Submodule.IsPrincipal.generator I
  have hgen : Ideal.span {((g.natAbs : ℕ) : ℤ)} = I := by
    rw [← Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)]
    exact Submodule.IsPrincipal.span_singleton_generator I
  refine ⟨g.natAbs, ?_, hgen.symm⟩
  have h0 : g.natAbs ≠ 0 := by
    intro hz
    apply hzero
    simpa [hz] using hgen.symm
  have h1 : g.natAbs ≠ 1 := by
    intro hz
    apply hunit
    simpa [hz] using hgen.symm
  omega

/-- A strict integer cover has a modulus divisible by two distinct primes. -/
theorem exists_mixed_modulus (C : StrictCoveringSystem ℤ) :
    ∃ i, ∃ n : ℕ, C.moduli i = Ideal.span {(n : ℤ)} ∧ 2 ≤ n.primeFactors.card := by
  classical
  by_contra hnone
  apply not_all_prime_power_moduli C
  intro i
  obtain ⟨n, hn, hgen⟩ := positive_modulus (C.moduli i) (C.ne_bot i) (C.ne_top i)
  have hpower : IsPrimePow n := by
    by_contra hnot
    have hnt := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hnot
    exact hnone ⟨i, n, hgen, Finset.one_lt_card_iff_nontrivial.mpr hnt⟩
  obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff n).mp hpower
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨p, hp, j, by simpa only [heq] using hgen⟩

#print axioms Erdos7Research.positive_modulus
#print axioms Erdos7Research.exists_mixed_modulus

end Erdos7Research

namespace Erdos7Research

/-- Restricting to a fibre of a prime shrinks a modulus by that prime
exactly when the prime divides the modulus. -/
theorem prime_reduced_modulus {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p.gcd m = if p ∣ m then m / p else m := by
  by_cases hm : p ∣ m
  · rw [if_pos hm, Nat.gcd_eq_left_iff_dvd.mpr hm]
  · rw [if_neg hm, (hp.coprime_iff_not_dvd.mpr hm).gcd_eq_one, Nat.div_one]

/-- Two different moduli collide on reducing by a prime exactly when they are
the prime-free modulus d and its once-divisible multiple d*p. -/
theorem prime_reduced_moduli_collide {p m n : ℕ} (hp : p.Prime) (hne : m ≠ n) :
    m / p.gcd m = n / p.gcd n ↔
      (¬ p ∣ m) ∧ n = m * p ∨ (¬ p ∣ n) ∧ m = n * p := by
  rw [prime_reduced_modulus hp m, prime_reduced_modulus hp n]
  constructor
  · intro h
    by_cases hm : p ∣ m
    · by_cases hn : p ∣ n
      · rw [if_pos hm, if_pos hn] at h
        exact (hne ((Nat.div_mul_cancel hm).symm.trans
          ((congrArg (fun x => x * p) h).trans (Nat.div_mul_cancel hn)))).elim
      · rw [if_pos hm, if_neg hn] at h
        exact Or.inr ⟨hn, (Nat.div_mul_cancel hm).symm.trans
          (congrArg (fun x => x * p) h)⟩
    · by_cases hn : p ∣ n
      · rw [if_neg hm, if_pos hn] at h
        exact Or.inl ⟨hm, (Nat.div_mul_cancel hn).symm.trans
          (congrArg (fun x => x * p) h.symm)⟩
      · rw [if_neg hm, if_neg hn] at h
        exact (hne h).elim
  · rintro (⟨hm, rfl⟩ | ⟨hn, rfl⟩)
    · have hd : p ∣ m * p := ⟨m, Nat.mul_comm m p⟩
      rw [if_neg hm, if_pos hd, Nat.mul_div_cancel m hp.pos]
    · have hd : p ∣ n * p := ⟨n, Nat.mul_comm n p⟩
      rw [if_pos hd, if_neg hn, Nat.mul_div_cancel n hp.pos]

/-- On an active fibre, the progression of modulus p*d becomes a single
progression of modulus d. -/
theorem fibre_active_projection {p d r a : ℤ} (hp : p ≠ 0) (ha : Int.ModEq p r a) :
    ∃ b : ℤ, ∀ y : ℤ, Int.ModEq (p * d) (r + p * y) a ↔ Int.ModEq d y b := by
  obtain ⟨b, hb⟩ := ha.dvd
  have ha' : a = r + p * b := by linarith
  refine ⟨b, fun y => ?_⟩
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ha',
    show r + p * b - (r + p * y) = p * (b - y) by ring]
  exact mul_dvd_mul_iff_left hp

/-- An inactive fibre misses the progression of modulus p*d. -/
theorem fibre_inactive_projection {p d r a y : ℤ} (ha : ¬ Int.ModEq p r a) :
    ¬ Int.ModEq (p * d) (r + p * y) a := by
  intro h
  obtain ⟨k, hk⟩ := h.dvd
  apply ha
  apply Int.modEq_iff_dvd.mpr
  refine ⟨d * k + y, ?_⟩
  linear_combination hk

/-- A progression coprime to the slope pulls back to one progression
of the same modulus in every fibre. -/
theorem fibre_coprime_projection {p d : ℕ} (hc : p.Coprime d) (r a : ℤ) :
    ∃ b : ℤ, ∀ y : ℤ, Int.ModEq (d : ℤ) (r + (p : ℤ) * y) a ↔
      Int.ModEq (d : ℤ) y b := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  refine ⟨u * (a - r), fun y => ?_⟩
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨u * k - v * y, ?_⟩
    linear_combination u * hk + y * huv
  · rintro ⟨k, hk⟩
    refine ⟨(p : ℤ) * k + v * (a - r), ?_⟩
    linear_combination (p : ℤ) * hk - (a - r) * huv

#print axioms prime_reduced_modulus
#print axioms prime_reduced_moduli_collide
#print axioms fibre_active_projection
#print axioms fibre_inactive_projection
#print axioms fibre_coprime_projection

end Erdos7Research
