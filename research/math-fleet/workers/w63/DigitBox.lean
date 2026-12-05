import Mathlib

/-!
# Prime-power digit coordinates and finite covering estimates

A fixed digit string determines one residue at each power of its base. The Chinese
remainder theorem realizes a finite collection of such strings at once. Covering
a finite product by sets fixing prescribed digits gives a lower bound on the
sum of their normalized sizes.
-/

namespace Erdos7Research

/-- Equality modulo a power detects exactly the low-order digits, including
leading zeroes in the fixed-length prefix. Digits are least significant first. -/
theorem lowDigits_eq_iff {p k : ℕ} (hp : 2 ≤ p) (a b : List ℕ)
    (ha : ∀ d ∈ a, d < p) (hb : ∀ d ∈ b, d < p)
    (hka : k ≤ a.length) (hkb : k ≤ b.length) :
    Nat.ModEq (p ^ k) (Nat.ofDigits p a) (Nat.ofDigits p b) ↔ a.take k = b.take k := by
  change Nat.ofDigits p a % p ^ k = Nat.ofDigits p b % p ^ k ↔ _
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take k (by omega) a ha,
    Nat.ofDigits_mod_pow_eq_ofDigits_take k (by omega) b hb]
  constructor
  · exact Nat.ofDigits_inj_of_len_eq (by omega)
      (by simp only [List.length_take]; omega)
      (fun d hd => ha d (List.mem_of_mem_take hd))
      (fun d hd => hb d (List.mem_of_mem_take hd))
  · intro h
    rw [h]

/-- A single natural number realizes every chosen digit string on finitely
many coprime bases, including each shorter power in the corresponding tower. -/
theorem realizeCrtDigits (bases : Finset ℕ) (digits : ℕ → List ℕ)
    (hp : ∀ p ∈ bases, 2 ≤ p) (hc : (bases : Set ℕ).Pairwise Nat.Coprime)
    (valid : ∀ p ∈ bases, ∀ d ∈ digits p, d < p) :
    ∃ x : ℕ, ∀ p ∈ bases, ∀ k ≤ (digits p).length,
      x % (p ^ k) = Nat.ofDigits p ((digits p).take k) := by
  classical
  let modulus (p : ℕ) := p ^ (digits p).length
  have hpos (p : ℕ) (h : p ∈ bases) : modulus p ≠ 0 := by
    have hlarge := hp p h
    exact pow_ne_zero _ (by omega)
  have hcop : (bases : Set ℕ).Pairwise (fun p q => (modulus p).Coprime (modulus q)) := by
    intro p hpm q hqm hne
    exact ((hc hpm hqm hne).pow_left _).pow_right _
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun p => Nat.ofDigits p (digits p))
    modulus bases hpos hcop
  refine ⟨x, ?_⟩
  intro p hmem k hk
  have hxy : Nat.ModEq (p ^ k) x (Nat.ofDigits p (digits p)) :=
    Nat.ModEq.of_dvd (pow_dvd_pow p hk) (hx p hmem)
  calc
    x % p ^ k = Nat.ofDigits p (digits p) % p ^ k := hxy
    _ = _ := Nat.ofDigits_mod_pow_eq_ofDigits_take k (by have := hp p hmem; omega)
      (digits p) (valid p hmem)

/-- A cover of a finite Cartesian product by cylinders has total normalized
cylinder capacity at least one. A fixed digit outside the box is allowed. -/
theorem box_cover_weight {ι κ : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (allowed : ∀ j, Finset (β j)) (nonempty : ∀ j, (allowed j).Nonempty)
    (rows : Finset κ) (support : κ → Finset ι) (digit : κ → ∀ j, β j)
    (covers : ∀ x : (∀ j, β j), (∀ j, x j ∈ allowed j) →
      ∃ i ∈ rows, ∀ j ∈ support i, x j = digit i j) :
    1 ≤ ∑ i ∈ rows, (1 : ℚ) / (∏ j ∈ support i, (allowed j).card : ℕ) := by
  classical
  let box := Fintype.piFinset allowed
  let cyl (i : κ) := Fintype.piFinset (fun j =>
    if j ∈ support i then {digit i j} else allowed j)
  let denom (i : κ) : ℕ := ∏ j ∈ support i, (allowed j).card
  have hsub : box ⊆ rows.biUnion cyl := by
    intro x hx
    have hval := Fintype.mem_piFinset.mp hx
    obtain ⟨i, hmem, hfix⟩ := covers x hval
    refine Finset.mem_biUnion.mpr ⟨i, hmem, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases hj : j ∈ support i
    · simp [hj, hfix j hj]
    · simpa [hj] using hval j
  have hmult (i : κ) : (cyl i).card * denom i = box.card := by
    dsimp only [cyl, denom, box]
    rw [Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.prod_ite_mem_eq (support i) (fun j => (allowed j).card),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases h : j ∈ support i <;> simp [h]
  have hden (i : κ) : 0 < denom i :=
    Finset.prod_pos (fun j _ => (nonempty j).card_pos)
  have hdiv (i : κ) : ((cyl i).card : ℚ) = (box.card : ℚ) / (denom i : ℚ) := by
    have h : (0 : ℚ) < denom i := by exact_mod_cast hden i
    apply (eq_div_iff h.ne').mpr
    exact_mod_cast hmult i
  have hcard : box.card ≤ ∑ i ∈ rows, (cyl i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hq : (box.card : ℚ) ≤ ∑ i ∈ rows, ((cyl i).card : ℚ) := by exact_mod_cast hcard
  simp_rw [hdiv] at hq
  have hzero : 0 < box.card := (Fintype.piFinset_nonempty.mpr nonempty).card_pos
  have hpos : (0 : ℚ) < box.card := by exact_mod_cast hzero
  change 1 ≤ ∑ i ∈ rows, (1 : ℚ) / (denom i : ℚ)
  by_contra! h
  have hlt := mul_lt_mul_of_pos_left h hpos
  simpa [Finset.mul_sum, div_eq_mul_inv] using (not_lt_of_ge hq)
    (by simpa [Finset.mul_sum, div_eq_mul_inv] using hlt)

/-- When precisely one digit per slot is erased, the capacity of a cylinder is
the reciprocal product of the (base minus one) factors at its fixed slots. -/
theorem erased_digit_cover_weight {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (base : ι → ℕ) (large : ∀ j, 2 ≤ base j) (erased : ∀ j, Fin (base j))
    (rows : Finset κ) (support : κ → Finset ι) (digit : κ → ∀ j, Fin (base j))
    (covers : ∀ x : (∀ j, Fin (base j)), (∀ j, x j ≠ erased j) →
      ∃ i ∈ rows, ∀ j ∈ support i, x j = digit i j) :
    1 ≤ ∑ i ∈ rows, (1 : ℚ) / (∏ j ∈ support i, (base j - 1) : ℕ) := by
  classical
  let allowed (j : ι) := Finset.univ.erase (erased j)
  have hc (j : ι) : (allowed j).card = base j - 1 := by
    simp [allowed]
  have hn (j : ι) : (allowed j).Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    have := large j
    omega
  have h := box_cover_weight allowed hn rows support digit (fun x hx =>
    covers x (fun j => (Finset.mem_erase.mp (hx j)).1))
  simpa only [hc] using h

end Erdos7Research

#print axioms Erdos7Research.lowDigits_eq_iff
#print axioms Erdos7Research.realizeCrtDigits
#print axioms Erdos7Research.box_cover_weight
#print axioms Erdos7Research.erased_digit_cover_weight
