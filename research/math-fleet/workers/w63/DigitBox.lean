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


namespace Erdos7Research

/-- The canonical nonnegative representative of an integer residue, written
with exactly as many base-p digits as the prescribed tower height. -/
def residueDigits (p h : ℕ) (r : ℤ) : List ℕ :=
  Nat.digitsAppend p h (r % (↑(p ^ h) : ℤ)).toNat

/-- Padded residue digits have the prescribed length, contain valid digits,
and encode the original signed residue modulo the full base power. -/
theorem residueDigits_spec {p : ℕ} (hp : 2 ≤ p) (h : ℕ) (r : ℤ) :
    (residueDigits p h r).length = h ∧
    (∀ d ∈ residueDigits p h r, d < p) ∧
    Int.ModEq (↑(p ^ h) : ℤ) (↑(Nat.ofDigits p (residueDigits p h r)) : ℤ) r := by
  let N := p ^ h
  have hN : 0 < N := pow_pos (by omega) _
  have hzN : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hnonneg : 0 ≤ r % (N : ℤ) := Int.emod_nonneg _ hzN.ne'
  have hcast : ((r % (N : ℤ)).toNat : ℤ) = r % (N : ℤ) := Int.toNat_of_nonneg hnonneg
  have hlt : (r % (N : ℤ)).toNat < N := by
    have hz : ((r % (N : ℤ)).toNat : ℤ) < (N : ℤ) := by
      rw [hcast]
      exact Int.emod_lt_of_pos _ hzN
    exact_mod_cast hz
  have hparams := Nat.mapsTo_digitsAppend (by omega : 1 < p) h hlt
  refine ⟨hparams.1, hparams.2, ?_⟩
  change Int.ModEq (N : ℤ)
    (↑(Nat.ofDigits p (Nat.digitsAppend p h (r % (N : ℤ)).toNat)) : ℤ) r
  rw [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, hcast]
  exact Int.mod_modEq _ _

/-- An integer cover must cover the low-order digit strings of every CRT point.
The level for each row/base can be any power dividing its modulus. -/
theorem cover_forces_digit_prefix {κ : Type*} (bases : Finset ℕ) (height : ℕ → ℕ)
    (rows : Finset κ) (modulus : κ → ℕ) (residue : κ → ℤ) (level : κ → ℕ → ℕ)
    (hp : ∀ p ∈ bases, 2 ≤ p) (hc : (bases : Set ℕ).Pairwise Nat.Coprime)
    (hlevel : ∀ i ∈ rows, ∀ p ∈ bases, level i p ≤ height p)
    (hfactor : ∀ i ∈ rows, ∀ p ∈ bases, p ^ level i p ∣ modulus i)
    (hcover : ∀ x : ℤ, ∃ i ∈ rows, Int.ModEq (↑(modulus i) : ℤ) x (residue i))
    (digits : ℕ → List ℕ) (hlength : ∀ p ∈ bases, (digits p).length = height p)
    (valid : ∀ p ∈ bases, ∀ d ∈ digits p, d < p) :
    ∃ i ∈ rows, ∀ p ∈ bases, (digits p).take (level i p) =
      (residueDigits p (height p) (residue i)).take (level i p) := by
  obtain ⟨x, hx⟩ := realizeCrtDigits bases digits hp hc valid
  obtain ⟨i, hi, hhit⟩ := hcover (x : ℤ)
  refine ⟨i, hi, ?_⟩
  intro p hmem
  have hp' := hp p hmem
  let k := level i p
  have hk : k ≤ height p := hlevel i hi p hmem
  have hk' : k ≤ (digits p).length := by rwa [hlength p hmem]
  have hw : Nat.ModEq (p ^ k) x (Nat.ofDigits p (digits p)) := by
    change x % p ^ k = Nat.ofDigits p (digits p) % p ^ k
    rw [hx p hmem k hk', Nat.ofDigits_mod_pow_eq_ofDigits_take k (by omega) _ (valid p hmem)]
  obtain ⟨hrowlen, hrowval, hrow⟩ := residueDigits_spec hp' (height p) (residue i)
  have hleft : Int.ModEq (↑(p ^ k) : ℤ) (x : ℤ) (residue i) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (hfactor i hi p hmem)) hhit
  have hright : Int.ModEq (↑(p ^ k) : ℤ)
      (↑(Nat.ofDigits p (residueDigits p (height p) (residue i))) : ℤ) (residue i) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hk)) hrow
  apply (lowDigits_eq_iff hp' _ _ (valid p hmem) hrowval hk' (hrowlen.symm ▸ hk)).mp
  exact hw.symm.trans (Int.natCast_modEq_iff.mp (hleft.trans hright.symm))

end Erdos7Research

namespace Erdos7Research

/-- Coordinates of the finite product of prime-power digit towers. -/
abbrev Slot (bases : Finset ℕ) (height : ℕ → ℕ) :=
  (p : ↥bases) × Fin (height (p : ℕ))

/-- The digit prescribed by an integer residue at a given slot. -/
def slotResidue {bases : Finset ℕ} {height : ℕ → ℕ}
    (r : ℤ) (s : Slot bases height) : ℕ :=
  ((residueDigits s.1 (height s.1) r)[s.2.val]?).getD 0

/-- Lift a covering of the integers to a finite digit box. Any class that
prescribes an erased digit at a slot dividing its modulus can be discarded.
This formulation also applies when selected slots come from composite bases. -/
theorem integer_cover_mass {κ : Type*} (bases : Finset ℕ) (height : ℕ → ℕ)
    (rows kept : Finset κ) (modulus : κ → ℕ) (residue : κ → ℤ) (level : κ → ℕ → ℕ)
    (hp : ∀ p ∈ bases, 2 ≤ p) (hc : (bases : Set ℕ).Pairwise Nat.Coprime)
    (hlevel : ∀ i ∈ rows, ∀ p ∈ bases, level i p ≤ height p)
    (hfactor : ∀ i ∈ rows, ∀ p ∈ bases, p ^ level i p ∣ modulus i)
    (hcover : ∀ x : ℤ, ∃ i ∈ rows, Int.ModEq (↑(modulus i) : ℤ) x (residue i))
    (support : κ → Finset (Slot bases height))
    (hsupport : ∀ i ∈ rows, ∀ s ∈ support i, s.2.val < level i s.1)
    (erased : Slot bases height → ℕ) (herased : ∀ s, erased s < s.1.val)
    (discard : ∀ i ∈ rows, i ∉ kept → ∃ s ∈ support i, slotResidue (residue i) s = erased s) :
    1 ≤ ∑ i ∈ kept, (1 : ℚ) / (∏ s ∈ support i, (s.1.val - 1) : ℕ) := by
  classical
  let allowed (s : Slot bases height) := (Finset.range s.1.val).erase (erased s)
  have hcard (s : Slot bases height) : (allowed s).card = s.1.val - 1 := by
    simp [allowed, Finset.card_erase_of_mem (Finset.mem_range.mpr (herased s))]
  have hnonempty (s : Slot bases height) : (allowed s).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    have := hp _ s.1.property
    omega
  suffices H : ∀ x : Slot bases height → ℕ, (∀ s, x s ∈ allowed s) →
      ∃ i ∈ kept, ∀ s ∈ support i, x s = slotResidue (residue i) s by
    simpa only [hcard] using box_cover_weight allowed hnonempty kept support
      (fun i s => slotResidue (residue i) s) H
  intro x hx
  let digits (p : ℕ) := if h : p ∈ bases then
    List.ofFn (fun j : Fin (height p) => x ⟨⟨p, h⟩, j⟩) else []
  have hlen (p : ℕ) (hp' : p ∈ bases) : (digits p).length = height p := by
    simp [digits, hp']
  have hvalid (p : ℕ) (hp' : p ∈ bases) (d : ℕ) (hd : d ∈ digits p) : d < p := by
    simp only [digits, dif_pos hp', List.mem_ofFn] at hd
    obtain ⟨j, rfl⟩ := hd
    exact Finset.mem_range.mp (Finset.mem_erase.mp (hx ⟨⟨p, hp'⟩, j⟩)).2
  obtain ⟨i, hi, hmatch⟩ := cover_forces_digit_prefix bases height rows modulus residue
    level hp hc hlevel hfactor hcover digits hlen hvalid
  have hcoord (s : Slot bases height) (hs : s ∈ support i) :
      x s = slotResidue (residue i) s := by
    have heq := congrArg (fun l : List ℕ => (l[s.2.val]?).getD 0) (hmatch s.1 s.1.property)
    simpa [List.getElem?_take, hsupport i hi s hs, digits, s.1.property,
      s.2.isLt, slotResidue] using heq
  have hkept : i ∈ kept := by
    by_contra h
    obtain ⟨s, hs, he⟩ := discard i hi h
    exact (Finset.mem_erase.mp (hx s)).1 ((hcoord s hs).trans he)
  exact ⟨i, hkept, hcoord⟩

end Erdos7Research

namespace Erdos7Research

/-- The fixed digit slots for a row with the indicated exponents. -/
noncomputable def exponentSlots (bases : Finset ℕ) (height exponent : ℕ → ℕ) :
    Finset (Slot bases height) :=
  Finset.univ.filter (fun s => s.2.val < exponent s.1)

/-- Taking the product over all fixed low-order digits gives the product of
base-minus-one raised to the exponents of the row. -/
theorem exponentSlots_product (bases : Finset ℕ) (height exponent : ℕ → ℕ)
    (bounded : ∀ p ∈ bases, exponent p ≤ height p) :
    (∏ s ∈ exponentSlots bases height exponent, (s.1.val - 1)) =
      ∏ p ∈ bases, (p - 1) ^ exponent p := by
  classical
  have ht (p : ↥bases) :
      (∏ j : Fin (height p), if j.val < exponent p then p.val - 1 else 1) =
        (p.val - 1) ^ exponent p := by
    rw [Fin.prod_univ_eq_prod_range (fun j => if j < exponent p then p.val - 1 else 1)]
    have hset : (Finset.range (height p)).filter (fun j => j < exponent p) =
        Finset.range (exponent p) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have := bounded p p.property
      omega
    rw [← Finset.prod_filter, hset]
    simp
  calc
    _ = ∏ s : Slot bases height, if s.2.val < exponent s.1 then s.1.val - 1 else 1 := by
      rw [exponentSlots, Finset.prod_filter]
    _ = ∏ p : ↥bases, (p.val - 1) ^ exponent p := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl (fun p _ => ht p)
    _ = _ := by
      rw [← Finset.attach_eq_univ]
      exact Finset.prod_attach bases (fun p : ℕ => (p - 1) ^ exponent p)

end Erdos7Research

#print axioms Erdos7Research.residueDigits_spec
#print axioms Erdos7Research.cover_forces_digit_prefix
#print axioms Erdos7Research.integer_cover_mass
#print axioms Erdos7Research.exponentSlots_product
