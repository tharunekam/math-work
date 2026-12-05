import SeedForestAllocation

/-! Exact integer values of the two root slots and every internal slot. -/

namespace SeedForestSlotProducts

open scoped BigOperators
open SeedForestSuppliers SeedForestAllocation

private theorem positive_value (a e : ℕ) (s : Bool ⊕ ℕ) :
    0 < value (2 ^ a + 1) ((53 ^ e + 1) / 2) s := by
  cases s with
  | inr p => exact Nat.succ_pos p
  | inl b =>
    cases b with
    | false => exact Nat.succ_pos _
    | true =>
      change 0 < (53 ^ e + 1 : ℕ) / 2
      have hp : 0 < (53 : ℕ) ^ e := by positivity
      omega

private theorem slot_dvd_left (P : Finset ℕ) (a e : ℕ) {s : Bool ⊕ ℕ} (hs : s ∈ slots P) :
    value (2 ^ a + 1) ((53 ^ e + 1) / 2) s ∣
      (2 ^ a + 1) * (53 ^ e + 1) * ∏ p ∈ P, (p + 1) := by
  cases s with
  | inr p =>
    have hp : p ∈ P := by simpa [slots, Finset.mem_image] using hs
    have hd : p + 1 ∣ ∏ q ∈ P, (q + 1) := Finset.dvd_prod_of_mem (fun q => q + 1) hp
    exact hd.trans ⟨(2 ^ a + 1) * (53 ^ e + 1), by ring⟩
  | inl b =>
    cases b with
    | false => exact ⟨(53 ^ e + 1) * ∏ p ∈ P, (p + 1), by change _ = (2 ^ a + 1) * _; ring⟩
    | true =>
      have oddPow : Odd (53 ^ e : ℕ) := (show Odd (53 : ℕ) from ⟨26, by decide⟩).pow
      obtain ⟨k, hk⟩ := oddPow
      have half : (53 ^ e + 1 : ℕ) / 2 ∣ 53 ^ e + 1 := ⟨2, by omega⟩
      exact half.trans ⟨(2 ^ a + 1) * ∏ p ∈ P, (p + 1), by ring⟩

private theorem prime_cover (P : Finset ℕ) (a e : ℕ) (primes : ∀ p ∈ P, Nat.Prime p)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p)
    {s : Bool ⊕ ℕ} (hs : s ∈ slots P) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ value (2 ^ a + 1) ((53 ^ e + 1) / 2) s) : q ∈ insert 2 (insert 53 P) := by
  have dall := hd.trans (slot_dvd_left P a e hs)
  rw [balance] at dall
  rcases hq.dvd_mul.mp dall with h | h
  · rcases hq.dvd_mul.mp h with h2 | h53
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow h2)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 53)).mp
          (hq.dvd_of_dvd_pow h53))))
  · obtain ⟨p, hp, hd'⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff id).mp h
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (primes p hp)).mp hd'
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq.symm ▸ hp))

/-- Every slot factors into its two distinguished prime powers and the product
of precisely the simple primes it supplies. -/
theorem slot_factorization (P : Finset ℕ) (a e : ℕ) (primes : ∀ p ∈ P, Nat.Prime p)
    (awayTwo : ∀ p ∈ P, p ≠ 2) (away53 : ∀ p ∈ P, p ≠ 53)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p)
    (supplier : ℕ → Bool ⊕ ℕ)
    (spec : ∀ q ∈ P, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q))
    {s : Bool ⊕ ℕ} (hs : s ∈ slots P) :
    let n := value (2 ^ a + 1) ((53 ^ e + 1) / 2) s
    n = 2 ^ n.factorization 2 * 53 ^ n.factorization 53 *
      ∏ q ∈ P.filter (fun q => supplier q = s), q := by
  classical
  let n := value (2 ^ a + 1) ((53 ^ e + 1) / 2) s
  have hn : n ≠ 0 := (positive_value a e s).ne'
  have cover : n.factorization.support ⊆ insert 2 (insert 53 P) := by
    intro q hq
    have hm : q ∈ n.primeFactors := by simpa only [Nat.support_factorization] using hq
    exact prime_cover P a e primes balance hs (Nat.prime_of_mem_primeFactors hm)
      (Nat.dvd_of_mem_primeFactors hm)
  have hn53 : 53 ∉ P := fun h => away53 53 h rfl
  have hn2 : 2 ∉ insert 53 P := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact awayTwo 2 h rfl
  have simple : (∏ q ∈ P, q ^ n.factorization q) =
      ∏ q ∈ P.filter (fun q => supplier q = s), q := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro q hq
    have h := spec q hq
    by_cases he : supplier q = s
    · have one := h.2.1
      rw [he] at one
      change n.factorization q = 1 at one
      rw [one, pow_one, if_pos he]
    · have zero : n.factorization q = 0 := h.2.2.2 s hs (Ne.symm he)
      rw [zero, pow_zero, if_neg he]
  change n = _
  calc
    n = n.factorization.prod (fun q k => q ^ k) := (Nat.prod_factorization_pow_eq_self hn).symm
    _ = ∏ q ∈ insert 2 (insert 53 P), q ^ n.factorization q :=
      Finsupp.prod_of_support_subset _ cover _ (fun _ _ => pow_zero _)
    _ = _ := by rw [Finset.prod_insert hn2, Finset.prod_insert hn53, simple, mul_assoc]

/-- Projection to the parent convention used by the component-product theorem. -/
def parent : Bool ⊕ ℕ → Option ℕ
  | .inl _ => none
  | .inr p => some p

private theorem recover_slot (c : ℕ → Bool) {s t : Bool ⊕ ℕ}
    (hp : parent s = parent t) (hc : slotColor c s = slotColor c t) : s = t := by
  cases s <;> cases t <;> simp_all [parent, slotColor]

private theorem restrict_fiber (P : Finset ℕ) (supplier : ℕ → Bool ⊕ ℕ) (c : ℕ → Bool)
    (colors : SeedForestColor.IsColoring P supplier c) (s : Bool ⊕ ℕ) :
    P.filter (fun q => supplier q = s) =
      (P.filter (fun q => c q = slotColor c s)).filter (fun q => parent (supplier q) = parent s) := by
  classical
  ext q
  simp only [Finset.mem_filter]
  have agree (hq : q ∈ P) : slotColor c (supplier q) = c q := by
    cases h : supplier q with
    | inl b => exact (colors.1 q hq b h).symm
    | inr p => exact (colors.2 q hq p h).symm
  constructor
  · rintro ⟨hq, he⟩
    exact ⟨⟨hq, (agree hq).symm.trans (congrArg (slotColor c) he)⟩, congrArg parent he⟩
  · rintro ⟨⟨hq, hc⟩, hp⟩
    exact ⟨hq, recover_slot c hp ((agree hq).trans hc)⟩

private theorem seeds_clear_two (a e : ℕ) (ha : ¬ 13 ∣ a) :
    (¬ (2 : ℕ) ∣ 2 ^ a + 1) ∧ (¬ (2 : ℕ) ∣ (53 ^ e + 1) / 2) := by
  constructor
  · cases a with
    | zero => exact (ha (dvd_zero 13)).elim
    | succ k =>
      intro hd
      have hp : 2 ∣ (2 : ℕ) ^ (k + 1) := ⟨2 ^ k, by rw [pow_succ, mul_comm]⟩
      have h1 : (2 : ℕ) ∣ 1 := by simpa using Nat.dvd_sub hd hp
      exact (by decide : ¬ (2 : ℕ) ∣ 1) h1
  · have hmod : Nat.ModEq 4 (53 ^ e) 1 := by
      simpa only [one_pow] using (show Nat.ModEq 4 53 1 from by decide).pow e
    have hr : (53 : ℕ) ^ e % 4 = 1 := hmod
    intro hd
    omega

/-- The root of each color is exactly the product of its externally supplied
primes. Every internal numerator is its two prime-power factors times the
product of its simple children in that same color. -/
theorem component_factors (P : Finset ℕ) (a e : ℕ) (primes : ∀ p ∈ P, Nat.Prime p)
    (awayTwo : ∀ p ∈ P, p ≠ 2) (away53 : ∀ p ∈ P, p ≠ 53) (ha : ¬ 13 ∣ a)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p)
    (supplier : ℕ → Bool ⊕ ℕ)
    (spec : ∀ q ∈ P, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q))
    (c : ℕ → Bool) (colors : SeedForestColor.IsColoring P supplier c) :
    (∀ b : Bool, value (2 ^ a + 1) ((53 ^ e + 1) / 2) (Sum.inl b) =
      ∏ q ∈ (P.filter (fun q => c q = b)).filter (fun q => parent (supplier q) = none), q) ∧
    ∀ p ∈ P, p + 1 = 2 ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53 *
      ∏ q ∈ (P.filter (fun q => c q = c p)).filter (fun q => parent (supplier q) = some p), q := by
  classical
  constructor
  · intro b
    have hs : Sum.inl b ∈ slots P := by cases b <;> simp [slots]
    have h := slot_factorization P a e primes awayTwo away53 balance supplier spec hs
    have h2 : ¬ 2 ∣ value (2 ^ a + 1) ((53 ^ e + 1) / 2) (Sum.inl b) := by
      cases b with
      | false => exact (seeds_clear_two a e ha).1
      | true => exact (seeds_clear_two a e ha).2
    have h53 : ¬ 53 ∣ value (2 ^ a + 1) ((53 ^ e + 1) / 2) (Sum.inl b) := by
      cases b with
      | false => exact (seeds_53_clear a e ha).1
      | true => exact (seeds_53_clear a e ha).2
    simp only [Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h53,
      pow_zero, one_mul] at h
    refine h.trans (Finset.prod_congr ?_ (fun _ _ => rfl))
    apply Finset.ext
    intro q
    have fiber := Finset.ext_iff.mp (restrict_fiber P supplier c colors (Sum.inl b)) q
    constructor
    · intro hq
      have src := fiber.mp (Finset.mem_filter.mpr (Finset.mem_filter.mp hq))
      obtain ⟨inside, parent_eq⟩ := Finset.mem_filter.mp src
      obtain ⟨mem, color_eq⟩ := Finset.mem_filter.mp inside
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem, color_eq⟩, parent_eq⟩
    · intro hq
      obtain ⟨inside, parent_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨mem, color_eq⟩ := Finset.mem_filter.mp inside
      have src := fiber.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem, color_eq⟩, parent_eq⟩)
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp src)
  · intro p hp
    have hs : Sum.inr p ∈ slots P := by simp [slots, Finset.mem_image, hp]
    have h := slot_factorization P a e primes awayTwo away53 balance supplier spec hs
    refine h.trans (congrArg (fun x : ℕ => 2^(p+1).factorization 2 * 53^(p+1).factorization 53 * x)
      (Finset.prod_congr ?_ (fun _ _ => rfl)))
    apply Finset.ext
    intro q
    have fiber := Finset.ext_iff.mp (restrict_fiber P supplier c colors (Sum.inr p)) q
    constructor
    · intro hq
      have src := fiber.mp (Finset.mem_filter.mpr (Finset.mem_filter.mp hq))
      obtain ⟨inside, parent_eq⟩ := Finset.mem_filter.mp src
      obtain ⟨mem, color_eq⟩ := Finset.mem_filter.mp inside
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem, color_eq⟩, parent_eq⟩
    · intro hq
      obtain ⟨inside, parent_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨mem, color_eq⟩ := Finset.mem_filter.mp inside
      have src := fiber.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem, color_eq⟩, parent_eq⟩)
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp src)

end SeedForestSlotProducts
