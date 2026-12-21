import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Arbitrarily large primes in the registered masked progression require
unbounded divisor search in any nested-obstruction method. The forward
exclusion allows all positive multipliers, while in the reverse exclusion
both the multiplier and the divisor range over the stated finite region. -/

namespace SierpinskiNestedEscape

def original : List (ℕ × ℕ) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

private theorem seed :
    original.all (fun z => decide (1<z.1 ∧ z.1≤127) && z.2.testBit 1) = true := by
  decide +kernel

private theorem unit_obstruction {s d : ℕ} (sp : 0<s) (ddiv : d ∣ s+1) :
    ¬ 5*s ∣ d+1 := by
  intro h
  have lower := Nat.le_of_dvd (by omega : 0<d+1) h
  have upper := Nat.le_of_dvd (by omega : 0<s+1) ddiv
  omega

private theorem at_one {p s d : ℕ} (reduced : p ≡ 1 [MOD d]) (hit : d ∣ s*p+1) :
    d ∣ s+1 := by
  have same : s*p+1 ≡ s+1 [MOD d] := by
    simpa only [Nat.mul_one] using (reduced.mul_left s).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr hit))

def escapePeriod (B : ℕ) : ℕ := 278460*(127+5*B).factorial

def boundedRegion (B p : ℕ) : Prop :=
  p%278460=1 ∧
    original.all (fun z => z.2.testBit (p%z.1)) = true ∧
    (∀ s d : ℕ, 0<s → 0<d → d≤B → d ∣ s*p+1 → ¬5*s ∣ d+1) ∧
    (∀ s d : ℕ, 0<s → 0<d → s≤B → d≤B → d ∣ s*p+1 → ¬5*s ∣ p+d)

theorem boundedRegion_of_one {B p : ℕ} (congruence : p ≡ 1 [MOD escapePeriod B]) :
    boundedRegion B p := by
  let h := 127+5*B
  let F := h.factorial
  change p ≡ 1 [MOD 278460*F] at congruence
  have cls : ∀ z : ℕ, 0<z → z≤h → p ≡ 1 [MOD z] := by
    intro z pos bound
    exact congruence.of_dvd ((Nat.dvd_factorial pos bound).trans (dvd_mul_left F 278460))
  have mainclass := congruence.of_dvd (show 278460 ∣ 278460*F from ⟨F,rfl⟩)
  have mainmod : p%278460=1 := by
    change p%278460=1%278460 at mainclass
    exact mainclass
  refine ⟨mainmod,?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro row member
    obtain ⟨dims,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp seed row member)
    have sizes : 1<row.1 ∧ row.1≤127 := of_decide_eq_true dims
    have rowclass := cls row.1 (by omega) (by dsimp [h]; omega)
    change p%row.1=1%row.1 at rowclass
    rw [Nat.mod_eq_of_lt sizes.1] at rowclass
    simpa only [rowclass] using bit
  · intro s d sp dp db hit
    exact unit_obstruction sp (at_one (cls d dp (by dsimp [h]; omega)) hit)
  · intro s d sp dp sb db hit divides
    have first := at_one (cls d dp (by dsimp [h]; omega)) hit
    have qclass := cls (5*s) (by omega) (by dsimp [h]; omega)
    have sum : p+d ≡ d+1 [MOD 5*s] := by
      simpa only [Nat.add_comm 1 d] using qclass.add_right d
    exact unit_obstruction sp first
      (Nat.modEq_zero_iff_dvd.mp (sum.symm.trans (Nat.modEq_zero_iff_dvd.mpr divides)))

/-- The first universal test cannot be refuted on these primes by any d≤B,
even with arbitrarily large multiplier s. The second cannot be refuted by
a pair with both s and d at most B. All 25 official mask tests hold. -/
theorem arbitrarily_large_masked_primes_escape (B L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ p%278460=1 ∧
      original.all (fun z => z.2.testBit (p%z.1)) = true ∧
      (∀ s d : ℕ, 0<s → 0<d → d≤B → d ∣ s*p+1 → ¬5*s ∣ d+1) ∧
      (∀ s d : ℕ, 0<s → 0<d → s≤B → d≤B → d ∣ s*p+1 → ¬5*s ∣ p+d) := by
  have positive : 0<escapePeriod B := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨p,prime,large,congruence⟩ := Nat.exists_prime_gt_modEq_one L positive.ne'
  exact ⟨p,prime,large,boundedRegion_of_one congruence⟩

end SierpinskiNestedEscape
