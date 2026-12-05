import FiniteTerminalCapacity
import Unitary53Seed23

/-! Capacity of ordinary prime-successor paths when 53 is the unique repeated
odd prime. The product and simple-prime lemmas come from the registered
repeated-53 reduction on which the research suite is staged. -/
namespace Unitary53TerminalPaths

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one single_dvd pair_dvd odd_dvd)

def ordinary (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 53)

def terminals (n : ℕ) : Finset ℕ :=
  (ordinary n).filter (fun p => ∀ r ∈ ordinary n, ¬r ∣ p+1)

def weight (p : ℕ) := (p+1).factorization 53
def potential (p : ℕ) := Nat.log 53 (p+1)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
  (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

private theorem vertex {p : ℕ} (member : p ∈ ordinary n) :
    p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  obtain ⟨pn, exclusions⟩ := Finset.mem_filter.mp member
  exact ⟨pn, Nat.prime_of_mem_primeFactors pn, exclusions⟩

include h unique in
private theorem single {p : ℕ} (member : p ∈ ordinary n) : p+1 ∣ 2*n := by
  obtain ⟨pn, _, p2, p53⟩ := vertex member
  have d := single_dvd h pn
  rwa [fac_one h.2.ne' unique pn p2 p53, pow_one, Nat.add_comm 1] at d

include h unique in
private theorem different_children {p s r : ℕ} (pm : p ∈ ordinary n) (sm : s ∈ ordinary n)
    (rm : r ∈ ordinary n) (fromP : r ∣ p+1) (fromS : r ∣ s+1) : p = s := by
  by_contra distinct
  obtain ⟨pn, _, p2, p53⟩ := vertex pm
  obtain ⟨sn, _, s2, s53⟩ := vertex sm
  obtain ⟨_, rp, r2, r53⟩ := vertex rm
  have pair := pair_dvd h pn sn distinct
  rw [fac_one h.2.ne' unique pn p2 p53, fac_one h.2.ne' unique sn s2 s53,
    pow_one, pow_one] at pair
  have both : r^2 ∣ (1+p)*(1+s) := by
    simpa only [sq, Nat.add_comm 1] using mul_dvd_mul fromP fromS
  have forced := odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) (both.trans pair)
  exact r53 ((unique r).mp ⟨rp, r2, forced⟩)

private theorem edge_bound {p r : ℕ} (pm : p ∈ ordinary n) (rm : r ∈ ordinary n)
    (edge : r ∣ p+1) : weight p + potential r ≤ potential p := by
  obtain ⟨_, pp, p2, _⟩ := vertex pm
  obtain ⟨_, rp, r2, r53⟩ := vertex rm
  have fp : Nat.Prime 53 := by decide
  have pw : 53^(weight p) ∣ p+1 :=
    (fp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr le_rfl
  have pair := (((Nat.coprime_primes fp rp).mpr (Ne.symm r53)).pow_left (weight p)).mul_dvd_of_dvd_of_dvd pw edge
  have pe := pp.odd_of_ne_two p2
  have even : 2 ∣ p+1 := by obtain ⟨k, hk⟩ := pe; omega
  have cop : Nat.Coprime 2 (53^(weight p)*r) :=
    ((by decide : Nat.Coprime 2 53).pow_right _).mul_right ((Nat.coprime_primes Nat.prime_two rp).mpr (Ne.symm r2))
  have le := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even pair)
  have rpos := rp.pos
  apply FiniteTerminalCapacity.log_edge (by decide : 1 < 53)
  calc 53^(weight p)*(r+1) ≤ 53^(weight p)*(2*r) := Nat.mul_le_mul_left _ (by omega)
       _ = 2*(53^(weight p)*r) := by ring
       _ ≤ p+1 := le

include h unique in
/-- Any additive weight that decreases along a chosen ordinary divisor is
controlled by the capacities of the terminal primes. -/
theorem weight_bound (charge height : ℕ → ℕ) (K : ℕ)
    (bounded : ∀ p ∈ ordinary n, height p ≤ K)
    (step : ∀ p ∈ ordinary n, ∀ r ∈ ordinary n, r ∣ p+1 → charge p + height r ≤ height p) :
    ∑ p ∈ ordinary n, charge p ≤ ∑ p ∈ terminals n, (K-height p+charge p) := by
  classical
  let U := ordinary n \ terminals n
  have child (p : ℕ) (hp : p ∈ U) : ∃ r ∈ ordinary n, r ∣ p+1 := by
    obtain ⟨pm, out⟩ := Finset.mem_sdiff.mp hp
    by_contra! missing
    exact out (Finset.mem_filter.mpr ⟨pm, missing⟩)
  let next (p : ℕ) := if hp : p ∈ U then (child p hp).choose else 0
  have valid (p : ℕ) (hp : p ∈ U) : next p ∈ ordinary n ∧ next p ∣ p+1 := by
    simpa only [next, dif_pos hp] using (child p hp).choose_spec
  apply FiniteTerminalCapacity.telescope (ordinary n) (terminals n) (Finset.filter_subset _ _)
    next charge height K (fun p hp => (valid p hp).1) _ _ bounded
  · intro p hp s hs eq
    have left := valid p hp
    have right := valid s hs
    exact different_children h unique (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hs).1 left.1
      left.2 (eq.symm ▸ right.2)
  · intro p hp
    exact step p (Finset.mem_sdiff.mp hp).1 (next p) (valid p hp).1 (valid p hp).2

include h unique in
/-- The total multiplicity of 53 in all ordinary successors is bounded by the
sum of the capacities of the terminal vertices. -/
theorem terminal_bound (K : ℕ) (bounded : ∀ p ∈ ordinary n, potential p ≤ K) :
    ∑ p ∈ ordinary n, weight p ≤ ∑ p ∈ terminals n, (K-potential p+weight p) :=
  weight_bound h unique weight potential K bounded (fun _ pm _ rm dv => edge_bound pm rm dv)

include h unique in
/-- Each terminal successor is exactly a power of two times a power of 53. -/
theorem terminal_form {p : ℕ} (mem : p ∈ terminals n) :
    p+1 = 2^((p+1).factorization 2)*53^(weight p) := by
  classical
  obtain ⟨pm, leaf⟩ := Finset.mem_filter.mp mem
  have restricted : (p+1).primeFactors ⊆ ({2,53} : Finset ℕ) := by
    intro r hr
    by_contra absent
    have notBoth : r ≠ 2 ∧ r ≠ 53 := by simpa using absent
    obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactors.mp hr
    have rn := odd_dvd ((Nat.coprime_primes prime Nat.prime_two).mpr notBoth.1)
      (dv.trans (single h unique pm))
    exact leaf r (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,rn,h.2.ne'⟩,notBoth⟩) dv
  calc p+1 = ∏ r ∈ (p+1).primeFactors, r^((p+1).factorization r) :=
         (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)).symm
       _ = ∏ r ∈ ({2,53} : Finset ℕ), r^((p+1).factorization r) := by
         apply Finset.prod_subset restricted
         intro r pair missing
         have rp : r.Prime := by
           simp only [Finset.mem_insert, Finset.mem_singleton] at pair
           rcases pair with rfl | rfl <;> decide
         have nd : ¬r ∣ p+1 := fun dv => missing (Nat.mem_primeFactors.mpr ⟨rp,dv,Nat.succ_ne_zero _⟩)
         rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]
       _ = _ := Finset.prod_pair (by decide : (2 : ℕ) ≠ 53)

end Unitary53TerminalPaths
