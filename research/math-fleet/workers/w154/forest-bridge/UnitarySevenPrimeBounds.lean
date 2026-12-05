import SeedForestCoreBridge
import SeedForestUnitaryInput
import SeedForestSlotProducts

/-! Seven mandatory prime factors force a lower bound on the 2-adic valuation of
an actual unitary perfect number whose only repeated odd prime is 53. -/
namespace UnitarySevenPrimeBounds

open scoped BigOperators
open SeedForestCoreBridge (side mass cost)
open SeedForestSuppliers (Supplies slots value)
open SeedForestSlotProducts (parent)
open SeedForestUnitaryInput (simplePrimes)

/-- Multiplicity of 53 contributed by the internal slots of this part. -/
def cost53 (S : Finset ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization 53

private theorem partition_sum (P : Finset ℕ) (color : ℕ → Bool) (f : ℕ → ℕ) :
    (∑ p ∈ side P color false, f p) + (∑ p ∈ side P color true, f p) = ∑ p ∈ P, f p := by
  unfold side
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases h : color p <;> simp [h]

private theorem component_equations (P : Finset ℕ) (a e : ℕ) (supplier : ℕ → Bool ⊕ ℕ)
    (c : ℕ → Bool) (primes : ∀ p ∈ P, Nat.Prime p) (away2 : ∀ p ∈ P, p ≠ 2)
    (away53 : ∀ p ∈ P, p ≠ 53) (ha13 : ¬ 13 ∣ a)
    (balance : (2^a+1)*(53^e+1)*(∏ p ∈ P, p+1) = 2^(a+1)*53^e*∏ p ∈ P, p)
    (spec : ∀ q ∈ P, Supplies P (2^a+1) ((53^e+1)/2) q (supplier q))
    (colors : SeedForestColor.IsColoring P supplier c) (b : Bool) :
    ((value (2^a+1) ((53^e+1)/2) (Sum.inl b) : ℕ) : ℚ) * mass (side P c b) =
      (2 : ℚ)^cost (side P c b) * (53 : ℚ)^cost53 (side P c b) := by
  classical
  let par := fun q => parent (supplier q)
  obtain ⟨roots, pieces⟩ := SeedForestSlotProducts.component_factors P a e primes away2 away53
    ha13 balance supplier spec c colors
  have closed (q : ℕ) (hq : q ∈ side P c b) (r : ℕ) (hqr : par q = some r) : r ∈ side P c b := by
    obtain ⟨hqP, hqb⟩ := Finset.mem_filter.mp hq
    have isSlot : supplier q = Sum.inr r := by
      cases h : supplier q with
      | inl j => simp [par, h, parent] at hqr
      | inr p =>
        have hp : p = r := Option.some.inj (by simpa only [par, h, parent] using hqr)
        rw [hp]
    have hr := (spec q hqP).1
    rw [isSlot] at hr
    have hrP : r ∈ P := by simpa [slots, Finset.mem_image] using hr
    exact Finset.mem_filter.mpr ⟨hrP, (colors.2 q hqP r isSlot).symm.trans hqb⟩
  have seedRat : ((value (2^a+1) ((53^e+1)/2) (Sum.inl b) : ℕ) : ℚ) =
      ∏ q ∈ (side P c b).filter (fun q => par q = none), (q : ℚ) := by
    exact_mod_cast roots b
  have factRat (p : ℕ) (hp : p ∈ side P c b) : (p : ℚ)+1 =
      ((2 : ℚ)^(p+1).factorization 2 * (53 : ℚ)^(p+1).factorization 53) *
        ∏ q ∈ (side P c b).filter (fun q => par q = some p), (q : ℚ) := by
    obtain ⟨hpP, hpb⟩ := Finset.mem_filter.mp hp
    have h := pieces p hpP
    rw [hpb] at h
    exact_mod_cast h
  calc
    _ = ∏ p ∈ side P c b, ((2 : ℚ)^(p+1).factorization 2 * (53 : ℚ)^(p+1).factorization 53) :=
      SeedForestProducts.component_product (side P c b) par _ _
        (fun p hp => (primes p (Finset.mem_filter.mp hp).1).pos.ne') closed seedRat factRat
    _ = _ := SeedForestProducts.collect_powers (side P c b)
      (fun p => (p+1).factorization 2) (fun p => (p+1).factorization 53) 2 53

/-- An actual coloring witnesses both allocated exponent bounds and both numerical bounds. -/
theorem allocated_core_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (hcore : ∀ p ∈ ({3,5,7,13,127,211,421} : Finset ℕ), p ∣ n)
    (ha : padicValNat 2 n % 4 = 2) (ha13 : ¬ 13 ∣ padicValNat 2 n) :
    ∃ c : ℕ → Bool,
      (82 ≤ cost53 (side (simplePrimes n) c false) ∧
       469 ≤ cost (side (simplePrimes n) c true) ∧ 482 ≤ padicValNat 2 n) ∧
      (3 ∣ padicValNat 2 n → 1948 ≤ cost53 (side (simplePrimes n) c false) ∧
       11157 ≤ cost (side (simplePrimes n) c true) ∧ 11178 ≤ padicValNat 2 n) := by
  classical
  let P := simplePrimes n
  let a := padicValNat 2 n
  let e := n.factorization 53
  have facts := SeedForestUnitaryInput.of_unitary hn hr hcore ha ha13
  obtain ⟨s,c,spec,colors,_⟩ := SeedForestAllocation.colored_allocation P a e facts.primes
    facts.away_two facts.away_53 facts.integer_balance
  have component := component_equations P a e s c facts.primes facts.away_two facts.away_53
    ha13 facts.integer_balance spec colors
  have ksplit : a = cost (side P c false) + cost (side P c true) :=
    facts.sum_two.symm.trans (partition_sum P c (fun p => (p+1).factorization 2)).symm
  have tsplit : e = cost53 (side P c false) + cost53 (side P c true) :=
    facts.sum_53.symm.trans (partition_sum P c (fun p => (p+1).factorization 53)).symm
  have eqU : ((2 : ℚ)^a+1)*mass (side P c false) =
      (2 : ℚ)^cost (side P c false) * (53 : ℚ)^cost53 (side P c false) := by
    simpa only [value, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using component false
  have half : 2*((53^e+1)/2 : ℕ) = 53^e+1 := by
    have hp : Odd (53^e : ℕ) := (show Odd (53 : ℕ) from ⟨26,by decide⟩).pow
    obtain ⟨m,hm⟩ := hp
    omega
  have halfRat : (53 : ℚ)^e+1 = 2 * (((53^e+1)/2 : ℕ) : ℚ) := by exact_mod_cast half.symm
  have eqV : ((53 : ℚ)^e+1)*mass (side P c true) =
      2*(2 : ℚ)^cost (side P c true) * (53 : ℚ)^cost53 (side P c true) := by
    have h := component true
    change (((53^e+1)/2 : ℕ) : ℚ) * mass (side P c true) = _ at h
    rw [halfRat, mul_assoc, h]
    ring
  refine ⟨c, ?_⟩
  exact SeedForestCoreBridge.bounds_from_component_products P s c a e _ _ _ _ facts.core_subset
    (fun p hp => (facts.primes p hp).pos) spec colors ha ksplit tsplit rfl eqU eqV

/-- Seven required simple primes give the two lower bounds on `padicValNat 2 n`. -/
theorem core_lower_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (hcore : ∀ p ∈ ({3,5,7,13,127,211,421} : Finset ℕ), p ∣ n)
    (ha : padicValNat 2 n % 4 = 2) (ha13 : ¬ 13 ∣ padicValNat 2 n) :
    482 ≤ padicValNat 2 n ∧ (3 ∣ padicValNat 2 n → 11178 ≤ padicValNat 2 n) := by
  obtain ⟨_, h, h3⟩ := allocated_core_bounds hn hr hcore ha ha13
  exact ⟨h.2.2, fun hd => (h3 hd).2.2⟩

end UnitarySevenPrimeBounds
