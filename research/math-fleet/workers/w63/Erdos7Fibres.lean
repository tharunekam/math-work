import Erdos7Support

/-!
# Restricting an odd cover to a prime fibre

For a hypothetical odd cover of least period, projection forces adjacent
pairs of moduli of the form d and dp in distinct active fibres.
-/

namespace Erdos7Research

/-- An original class meets the selected affine fibre. -/
def hitsPrimeFibre (p m : ℕ) (r a : ℤ) : Prop :=
  ∃ y : ℤ, Int.ModEq (m : ℤ) (r + (p : ℤ) * y) a

/-- For a fibre on which the pure class of modulus p is inactive, either there
is an active collision pair d,dp or the projected classes give an odd distinct
cover by moduli greater than one dividing L/p. -/
theorem good_fibre_pair_or_smaller_cover
    (s : Finset ℕ) (a : ℕ → ℤ) (p L : ℕ) (r : ℤ)
    (hp : p.Prime) (hpL : p ∣ L)
    (hmod : ∀ m ∈ s, 1 < m ∧ Odd m ∧ m ∣ L)
    (hcover : ∀ x : ℤ, ∃ m ∈ s, Int.ModEq (m : ℤ) x (a m))
    (hgood : p ∈ s → ¬ Int.ModEq (p : ℤ) r (a p)) :
    (∃ d : ℕ, (¬ p ∣ d) ∧ d ∈ s ∧ d * p ∈ s ∧
      hitsPrimeFibre p d r (a d) ∧ hitsPrimeFibre p (d*p) r (a (d*p))) ∨
    (∃ (t : Finset ℕ) (b : ℕ → ℤ),
      (∀ d ∈ t, 1 < d ∧ Odd d ∧ d ∣ L/p) ∧
      ∀ y : ℤ, ∃ d ∈ t, Int.ModEq (d : ℤ) y (b d)) := by
  classical
  let active := s.filter (fun m => hitsPrimeFibre p m r (a m))
  let red (m : ℕ) := m / p.gcd m
  have info {m} (hm : m ∈ active) : m ∈ s ∧ hitsPrimeFibre p m r (a m) :=
    Finset.mem_filter.mp hm
  have compatible {m} (hm : m ∈ active) (hd : p ∣ m) :
      Int.ModEq (p : ℤ) r (a m) := by
    obtain ⟨y, hy⟩ := (info hm).2
    have hmove : Int.ModEq (p : ℤ) r (r + (p : ℤ) * y) :=
      Int.modEq_iff_dvd.mpr ⟨y, by ring⟩
    have hdiv : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
    exact hmove.trans (hy.of_dvd hdiv)
  by_cases collision : ∃ d : ℕ, (¬ p ∣ d) ∧ d ∈ s ∧ d * p ∈ s ∧
      hitsPrimeFibre p d r (a d) ∧ hitsPrimeFibre p (d*p) r (a (d*p))
  · exact Or.inl collision
  apply Or.inr
  have inj {m n} (hm : m ∈ active) (hn : n ∈ active) (he : red m = red n) :
      m = n := by
    by_contra hne
    rcases (prime_reduced_moduli_collide hp hne).mp he with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · exact collision ⟨m, hd, (info hm).1, (info hn).1, (info hm).2, (info hn).2⟩
    · exact collision ⟨n, hd, (info hn).1, (info hm).1, (info hn).2, (info hm).2⟩
  have reduced_properties {m} (hm : m ∈ active) :
      1 < red m ∧ Odd (red m) ∧ red m ∣ L / p := by
    obtain ⟨hlarge, hodd, hperiod⟩ := hmod m (info hm).1
    dsimp only [red]
    rw [prime_reduced_modulus hp m]
    by_cases hd : p ∣ m
    · rw [if_pos hd]
      have hmul := Nat.div_mul_cancel hd
      have hpos : 0 < m / p :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
      have hlarge' : 1 < m / p := by
        by_contra! hle
        have heq : m / p = 1 := by omega
        have hmp : m = p := by simpa only [heq, one_mul] using hmul.symm
        subst m
        exact hgood (info hm).1 (compatible hm (dvd_refl p))
      have hdivide : p * (m / p) ∣ p * (L / p) := by
        simpa only [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hpL] using hperiod
      exact ⟨hlarge', hodd.of_dvd_nat ⟨p, hmul.symm⟩,
        (Nat.mul_dvd_mul_iff_left hp.pos).mp hdivide⟩
    · rw [if_neg hd]
      have hdivide : m ∣ p * (L / p) := by
        simpa only [Nat.mul_div_cancel' hpL] using hperiod
      exact ⟨hlarge, hodd,
        (hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left hdivide⟩
  have projected (m : ℕ) (hm : m ∈ active) :
      ∃ b : ℤ, ∀ y : ℤ, Int.ModEq (m : ℤ) (r + (p : ℤ) * y) (a m) ↔
        Int.ModEq ((red m : ℕ) : ℤ) y b := by
    dsimp only [red]
    rw [prime_reduced_modulus hp m]
    by_cases hd : p ∣ m
    · rw [if_pos hd]
      have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hmul : (p : ℤ) * ((m / p : ℕ) : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd
      have h := fibre_active_projection (d := ((m / p : ℕ) : ℤ)) hpz (compatible hm hd)
      simpa only [hmul] using h
    · rw [if_neg hd]
      exact fibre_coprime_projection (hp.coprime_iff_not_dvd.mpr hd) r (a m)
  let oldResidue (m : ℕ) : ℤ := if hm : m ∈ active then (projected m hm).choose else 0
  let residue (d : ℕ) : ℤ :=
    if h : ∃ m ∈ active, red m = d then oldResidue h.choose else 0
  refine ⟨active.image red, residue, ?_, ?_⟩
  · intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    exact reduced_properties hm
  · intro y
    obtain ⟨m, hm, hy⟩ := hcover (r + (p : ℤ) * y)
    have hactive : m ∈ active := Finset.mem_filter.mpr ⟨hm, y, hy⟩
    refine ⟨red m, Finset.mem_image_of_mem _ hactive, ?_⟩
    have hw : ∃ n ∈ active, red n = red m := ⟨m, hactive, rfl⟩
    have heq : hw.choose = m := inj hw.choose_spec.1 hactive hw.choose_spec.2
    dsimp only [residue]
    rw [dif_pos hw, heq]
    dsimp only [oldResidue]
    rw [dif_pos hactive]
    exact ((projected m hactive).choose_spec y).mp hy

#print axioms good_fibre_pair_or_smaller_cover

end Erdos7Research

namespace Erdos7Research

/-- A positive common period for a finite cover indexed by its distinct odd moduli. -/
def HasOddDistinctCoverAt (L : ℕ) : Prop :=
  0 < L ∧ ∃ (s : Finset ℕ) (a : ℕ → ℤ),
    (∀ m ∈ s, 1 < m ∧ Odd m ∧ m ∣ L) ∧
    ∀ x : ℤ, ∃ m ∈ s, Int.ModEq (m : ℤ) x (a m)

/-- If the quotient period L/p cannot support an odd distinct cover,
the p-fibres force distinct active collision pairs in the cover at L. -/
theorem prime_pair_count_of_no_quotient_cover
    (s : Finset ℕ) (a : ℕ → ℤ) (p L : ℕ)
    (hp : p.Prime) (hpL : p ∣ L) (hL : 0 < L)
    (hquot : ¬ HasOddDistinctCoverAt (L / p))
    (hmod : ∀ m ∈ s, 1 < m ∧ Odd m ∧ m ∣ L)
    (hcover : ∀ x : ℤ, ∃ m ∈ s, Int.ModEq (m : ℤ) x (a m)) :
    p - 1 ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card ∧
    (p ∉ s → p ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card) := by
  classical
  let pairs := s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)
  let good := Finset.univ.filter (fun i : Fin p =>
    p ∈ s → ¬ Int.ModEq (p : ℤ) ((i.val : ℕ) : ℤ) (a p))
  have witness (i : Fin p) (hi : i ∈ good) :
      ∃ d ∈ pairs, hitsPrimeFibre p (d*p) (i.val : ℤ) (a (d*p)) := by
    have hg := (Finset.mem_filter.mp hi).2
    rcases good_fibre_pair_or_smaller_cover s a p L (i.val : ℤ)
        hp hpL hmod hcover hg with ⟨d, hd, hm, hdm, _, hhit⟩ | hsmall
    · exact ⟨d, Finset.mem_filter.mpr ⟨hm, hd, hdm⟩, hhit⟩
    · exact (hquot ⟨Nat.div_pos (Nat.le_of_dvd hL hpL) hp.pos, hsmall⟩).elim
  let chosen (i : Fin p) : ℕ :=
    if hi : i ∈ good then (witness i hi).choose else 0
  have chosen_spec (i : Fin p) (hi : i ∈ good) :
      chosen i ∈ pairs ∧ hitsPrimeFibre p (chosen i * p) (i.val : ℤ) (a (chosen i * p)) := by
    dsimp only [chosen]
    rw [dif_pos hi]
    exact (witness i hi).choose_spec
  have unique {i j : Fin p} {z : ℤ}
      (hi : Int.ModEq (p : ℤ) (i.val : ℤ) z)
      (hj : Int.ModEq (p : ℤ) (j.val : ℤ) z) : i = j := by
    apply Fin.ext
    exact (Int.natCast_modEq_iff.mp (hi.trans hj.symm)).eq_of_lt_of_lt i.isLt j.isLt
  have tag (i : Fin p) (hi : i ∈ good) :
      Int.ModEq (p : ℤ) (i.val : ℤ) (a (chosen i * p)) := by
    obtain ⟨y, hy⟩ := (chosen_spec i hi).2
    have hd : p ∣ chosen i * p := ⟨chosen i, Nat.mul_comm _ _⟩
    have hpz : (p : ℤ) ∣ ((chosen i * p : ℕ) : ℤ) := by exact_mod_cast hd
    have hmove : Int.ModEq (p : ℤ) (i.val : ℤ) ((i.val : ℤ) + (p : ℤ) * y) :=
      Int.modEq_iff_dvd.mpr ⟨y, by ring⟩
    exact hmove.trans (hy.of_dvd hpz)
  have hinj : good.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn chosen (fun i hi => (chosen_spec i hi).1)
    intro i hi j hj he
    have hjtag := tag j hj
    rw [← he] at hjtag
    exact unique (tag i hi) hjtag
  have bad_hit {i : Fin p} (hi : i ∈ Finset.univ \ good) :
      Int.ModEq (p : ℤ) (i.val : ℤ) (a p) := by
    by_contra hx
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun _ => hx⟩)
  have hbad : (Finset.univ \ good).card ≤ 1 := Finset.card_le_one.mpr
    (fun _ hi _ hj => unique (bad_hit hi) (bad_hit hj))
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  have htotal : (Finset.univ \ good).card + good.card = p := by simpa using hs
  change p - 1 ≤ pairs.card ∧ (p ∉ s → p ≤ pairs.card)
  refine ⟨by omega, ?_⟩
  intro habs
  have hg : good = Finset.univ := by
    ext i
    simp [good, habs]
  simpa only [hg, Finset.card_univ, Fintype.card_fin] using hinj

/-- At a least possible positive period, at least p-1 different prime-free
moduli d occur together with d*p. If the pure modulus p is absent, at least p
such pairs are required. -/
theorem minimal_period_prime_pair_count
    (s : Finset ℕ) (a : ℕ → ℤ) (p L : ℕ)
    (hp : p.Prime) (hpL : p ∣ L) (hL : 0 < L)
    (hmin : ∀ K < L, ¬ HasOddDistinctCoverAt K)
    (hmod : ∀ m ∈ s, 1 < m ∧ Odd m ∧ m ∣ L)
    (hcover : ∀ x : ℤ, ∃ m ∈ s, Int.ModEq (m : ℤ) x (a m)) :
    p - 1 ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card ∧
    (p ∉ s → p ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card) :=
  prime_pair_count_of_no_quotient_cover s a p L hp hpL hL
    (hmin (L / p) (Nat.div_lt_self hL hp.one_lt)) hmod hcover

/-- Every positive covered period has a least covered divisor. A single cover
with that period satisfies the active-pair counts simultaneously for every
prime divisor. -/
theorem covered_period_has_pair_rich_divisor (B : ℕ) (hB : HasOddDistinctCoverAt B) :
    ∃ L : ℕ, L ∣ B ∧ 0 < L ∧
      (∀ K : ℕ, K ∣ B → HasOddDistinctCoverAt K → L ≤ K) ∧
      ∃ (s : Finset ℕ) (a : ℕ → ℤ),
        (∀ m ∈ s, 1 < m ∧ Odd m ∧ m ∣ L) ∧
        (∀ x : ℤ, ∃ m ∈ s, Int.ModEq (m : ℤ) x (a m)) ∧
        ∀ p : ℕ, p.Prime → p ∣ L →
          p - 1 ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card ∧
          (p ∉ s → p ≤ (s.filter (fun d => (¬ p ∣ d) ∧ d*p ∈ s)).card) := by
  classical
  have hex : ∃ K : ℕ, K ∣ B ∧ HasOddDistinctCoverAt K := ⟨B, dvd_refl B, hB⟩
  let L := Nat.find hex
  have hfound : L ∣ B ∧ HasOddDistinctCoverAt L := Nat.find_spec hex
  obtain ⟨hLB, hL, s, a, hmod, hcover⟩ := hfound
  have least (K : ℕ) (hd : K ∣ B) (hc : HasOddDistinctCoverAt K) : L ≤ K :=
    Nat.find_min' hex ⟨hd, hc⟩
  refine ⟨L, hLB, hL, least, s, a, hmod, hcover, ?_⟩
  intro p hp hpL
  refine prime_pair_count_of_no_quotient_cover s a p L hp hpL hL ?_ hmod hcover
  intro hq
  have hd : L / p ∣ L := ⟨p, (Nat.div_mul_cancel hpL).symm⟩
  exact (Nat.not_le_of_lt (Nat.div_lt_self hL hp.one_lt))
    (least (L / p) (hd.trans hLB) hq)

#print axioms prime_pair_count_of_no_quotient_cover
#print axioms minimal_period_prime_pair_count
#print axioms covered_period_has_pair_rich_divisor

end Erdos7Research
