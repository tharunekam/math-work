import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Exact counts for unions of classes specified by required and forbidden divisors. -/
namespace FiniteMultipleSieve

def members (N a : ℕ) (ds : List ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter fun u => a ∣ u ∧ ds.all (fun d => decide (¬d ∣ u)) = true

theorem mem_members {N a u : ℕ} {ds : List ℕ} :
    u ∈ members N a ds ↔ 0 < u ∧ u ≤ N ∧ a ∣ u ∧ ∀ d ∈ ds, ¬d ∣ u := by
  simp [members, List.all_eq_true, and_assoc]

def count (N a : ℕ) : List ℕ → ℕ
  | [] => N / a
  | d :: ds => count N a ds - count N (Nat.lcm a d) ds

/-- Least common multiples count simultaneous divisibility restrictions exactly. -/
theorem card_members (N a : ℕ) (ds : List ℕ) : (members N a ds).card = count N a ds := by
  induction ds generalizing a with
  | nil => simpa [members, count] using Nat.Ioc_filter_dvd_card_eq_div N a
  | cons d ds ih =>
    have subset : members N (Nat.lcm a d) ds ⊆ members N a ds := by
      intro x hx
      obtain ⟨pos, bound, dvd, avoids⟩ := mem_members.mp hx
      exact mem_members.mpr ⟨pos, bound, (Nat.dvd_lcm_left a d).trans dvd, avoids⟩
    have split : members N a (d :: ds) = members N a ds \ members N (Nat.lcm a d) ds := by
      ext x
      simp only [Finset.mem_sdiff, mem_members, List.forall_mem_cons, Nat.lcm_dvd_iff]
      tauto
    rw [split, Finset.card_sdiff_of_subset subset, ih, ih, count]

/-- Counts scale exactly at multiples of a common period. -/
theorem count_scale (P k a : ℕ) (ds : List ℕ) (base : a ∣ P) (period : ∀ d ∈ ds, d ∣ P) :
    count (k*P) a ds = k*count P a ds := by
  induction ds generalizing a with
  | nil => simpa only [count] using Nat.mul_div_assoc k base
  | cons d ds ih =>
    have rest : ∀ t ∈ ds, t ∣ P := fun t ht => period t (List.mem_cons_of_mem _ ht)
    have both := Nat.lcm_dvd base (period d List.mem_cons_self)
    simp only [count, ih a base rest, ih (Nat.lcm a d) both rest, Nat.mul_sub]

abbrev Row := ℕ × List ℕ

def covered (N : ℕ) : List Row → Finset ℕ
  | [] => ∅
  | r :: rs => members N r.1 r.2 ∪ covered N rs

def total (N : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => count N r.1 r.2 + total N rs

theorem mem_covered {N u : ℕ} {rows : List Row} :
    u ∈ covered N rows ↔ ∃ r ∈ rows, u ∈ members N r.1 r.2 := by
  induction rows with
  | nil => simp [covered]
  | cons r rs ih => simp [covered, ih]

theorem card_covered_le (N : ℕ) (rows : List Row) : (covered N rows).card ≤ total N rows := by
  induction rows with
  | nil => simp [covered, total]
  | cons r rs ih =>
    calc (covered N (r :: rs)).card ≤ (members N r.1 r.2).card + (covered N rs).card :=
           Finset.card_union_le _ _
         _ ≤ total N (r :: rs) := by rw [card_members, total]; omega

theorem cell_monotone {a N M : ℕ} (ds : List ℕ) (hle : N ≤ M) :
    members N a ds ⊆ members M a ds := by
  intro u hu
  obtain ⟨pos, bound, dvd, avoids⟩ := mem_members.mp hu
  exact mem_members.mpr ⟨pos, bound.trans hle, dvd, avoids⟩

theorem total_scale (P k : ℕ) (rows : List Row)
    (period : ∀ r ∈ rows, r.1 ∣ P ∧ ∀ d ∈ r.2, d ∣ P) :
    total (k*P) rows = k*total P rows := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    obtain ⟨base, divisors⟩ := period r List.mem_cons_self
    have rest := ih (fun t ht => period t (List.mem_cons_of_mem _ ht))
    simp only [total, count_scale P k r.1 r.2 base divisors, rest, Nat.mul_add]

/-- An arbitrary prefix is included in the next complete period. -/
theorem prefix_bound {N P : ℕ} (positive : 0 < P) (rows : List Row)
    (period : ∀ r ∈ rows, r.1 ∣ P ∧ ∀ d ∈ r.2, d ∣ P) :
    (covered N rows).card ≤ (N/P+1)*total P rows := by
  have next : N ≤ (N/P+1)*P := by
    have hd := Nat.mod_add_div N P
    have hr := Nat.mod_lt N positive
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/P) P]
    omega
  have sub : covered N rows ⊆ covered ((N/P+1)*P) rows := by
    intro u hu
    obtain ⟨r, hr, hmem⟩ := mem_covered.mp hu
    exact mem_covered.mpr ⟨r, hr, cell_monotone r.2 next hmem⟩
  exact ((Finset.card_le_card sub).trans (card_covered_le _ _)).trans_eq (total_scale P _ rows period)

/-- A finite dyadic partition and its single unrestricted tail. -/
theorem dyadic_partition (c u : ℕ) :
    2^c ∣ u ∨ ∃ j < c, 2^j ∣ u ∧ ¬2*2^j ∣ u := by
  induction c with
  | zero => simp
  | succ c ih =>
    rcases ih with d | ⟨j, hj, d, nd⟩
    · by_cases next : 2^(c+1) ∣ u
      · exact Or.inl next
      · exact Or.inr ⟨c, Nat.lt_succ_self _, d, by simpa [pow_succ, Nat.mul_comm] using next⟩
    · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self _), d, nd⟩

/-- Multiplying a number in an odd quotient class preserves the class for the scaled divisor. -/
theorem scaled_remainder {K u a d : ℕ} (hd : a*d ∣ u) (nd : ¬2*a ∣ u) :
    (K*u) % (2*((K*a)*d)) = (K*a)*d := by
  obtain ⟨t, ht⟩ := hd
  have odd : t % 2 = 1 := by
    by_contra hn
    have even : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v, hv⟩ := even
    exact nd ⟨d*v, by rw [ht, hv]; ring⟩
  calc (K*u) % (2*((K*a)*d)) = (((K*a)*d)*t) % (((K*a)*d)*2) := by
         rw [ht]; congr 1 <;> ring
       _ = _ := by rw [Nat.mul_mod_mul_left, odd, Nat.mul_one]

end FiniteMultipleSieve
