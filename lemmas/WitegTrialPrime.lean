module
prelude
public import WitegMaskTables
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.List.Nat.Prod
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.ByCases

@[expose] public section
namespace WitegTrialPrime

def trialFactors : List Nat := (List.range 158).map Nat.succ

private theorem mem_factors {d : Nat} : d ∈ trialFactors ↔ 0 < d ∧ d ≤ 158 := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨pos,bound⟩
    exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),by omega⟩

private theorem product_eq : trialFactors.prod = WitegMaskTables.trial := by decide +kernel

private theorem member_divides {d : Nat} {xs : List Nat} (h : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

private theorem coprime_product (q : Nat) (xs : List Nat) (h : ∀ x ∈ xs, q.Coprime x) :
    q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.gcd_one_right q
  | cons x xs ih => exact (h x (by simp)).mul_right (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

/-- The right side is the canonical bounded-divisor characterization of a
natural prime. The entire factorial-gcd equivalence uses only stock Lean. -/
theorem gcd_iff_prime_def {q : Nat} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.gcd WitegMaskTables.trial = 1 ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1 := by
  constructor
  · intro ok
    refine ⟨by omega,?_⟩
    intro m less divides
    by_cases one : m = 1
    · exact one
    obtain ⟨n,eq⟩ := divides
    have mp : 2 ≤ m := by
      by_cases h : m=0
      · simp [h] at eq; omega
      · omega
    have np : 2 ≤ n := by
      by_cases h : n=0
      · simp [h] at eq; omega
      · by_cases j : n=1
        · simp [j] at eq; omega
        · omega
    have witness : ∃ d, 2≤d ∧ d≤158 ∧ d∣q := by
      by_cases h : m≤158
      · exact ⟨m,mp,h,⟨n,eq⟩⟩
      · have short : n≤158 := by
          by_cases h' : n≤158
          · exact h'
          · have wide := Nat.mul_le_mul (by omega : 159≤m) (by omega : 159≤n)
            omega
        exact ⟨n,np,short,⟨m,by rw [eq,Nat.mul_comm]⟩⟩
    obtain ⟨d,hd,top,dq⟩ := witness
    have dtrial : d∣WitegMaskTables.trial := product_eq ▸ member_divides (mem_factors.mpr ⟨by omega,top⟩)
    have both := Nat.dvd_gcd dq dtrial
    rw [ok] at both
    have := Nat.le_of_dvd (by decide : 0<1) both
    omega
  · rintro ⟨_,prime⟩
    rw [← product_eq]
    apply coprime_product
    intro x hx
    obtain ⟨pos,short⟩ := mem_factors.mp hx
    have small := Nat.le_of_dvd pos (Nat.gcd_dvd_right q x)
    exact prime _ (by omega) (Nat.gcd_dvd_left q x)

end WitegTrialPrime
