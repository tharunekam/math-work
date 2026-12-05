import ResidualCertificate

namespace HouZengCertificate

open Finset OMA.S_oeis_a154404

/-- A table of proper divisors can leave any finite set of pairs unresolved. -/
theorem a_le_exception_card (n S T : ℕ) (exceptions : Finset (ℕ × ℕ))
    (hF : n < Nat.fib S) (hC : n < catalan T)
    (cover : ∀ s, 2 ≤ s → s < S → ∀ t, 1 ≤ t → t < T →
      (s, t) ∈ exceptions ∨ Rejected (residual n s t)) :
    a n ≤ exceptions.card := by
  classical
  unfold a
  apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ × ℕ => x.2)
  · rintro ⟨p, s, t⟩ hx
    obtain ⟨hbox, hp, ho, hsum⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hpair⟩ := Finset.mem_product.mp hbox
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hpair
    change p + Nat.fib s + catalan t = n at hsum
    have hsb : s < S := by
      by_contra! he
      have hm := Nat.fib_mono he
      omega
    have htb : t < T := by
      by_contra! he
      have hm := catalan_monotone he
      omega
    rcases cover s (Finset.mem_Icc.mp hs).1 hsb t (Finset.mem_Icc.mp ht).1 htb with hm | hj
    · exact hm
    · have he : residual n s t = p := by unfold residual; omega
      rw [he] at hj
      exact False.elim ((rejected_iff p).mp hj ⟨hp, ho⟩)
  · rintro ⟨p, s, t⟩ hx ⟨q, u, v⟩ hy he
    change (s, t) = (u, v) at he
    cases he
    have hsumP := (Finset.mem_filter.mp hx).2.2.2
    have hsumQ := (Finset.mem_filter.mp hy).2.2.2
    change p + Nat.fib s + catalan t = n at hsumP
    change q + Nat.fib s + catalan t = n at hsumQ
    have h : p = q := by omega
    subst q
    rfl

/-- The multiplicative recurrence avoids expanding the Catalan convolution at each entry. -/
def centralValue : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * (2 * k + 1) * centralValue k) / (k + 1)

theorem centralValue_eq (k : ℕ) : centralValue k = Nat.centralBinom k := by
  induction k with
  | zero => simp [centralValue]
  | succ k ih =>
    rw [centralValue, ih, ← Nat.succ_mul_centralBinom_succ]
    simp

def catalanValue (t : ℕ) : ℕ := centralValue t / (t + 1)

theorem catalanValue_eq (t : ℕ) : catalanValue t = catalan t := by
  rw [catalanValue, centralValue_eq, catalan_eq_centralBinom_div]

def tableRowOK (n T s : ℕ) (exceptions : List (ℕ × ℕ)) (factors : List ℕ) : Bool :=
  (List.range T).all fun t =>
    let r := n - (Nat.fastFib s + catalanValue t)
    let d := factors.getD t 0
    decide (s < 2 ∨ t < 1 ∨ (s, t) ∈ exceptions ∨ r < 3 ∨ (2 ≤ d ∧ d < r ∧ r % d = 0))

theorem row_covers (n T s : ℕ) (exceptions : List (ℕ × ℕ)) (factors : List ℕ)
    (h : tableRowOK n T s exceptions factors = true) (hs : 2 ≤ s) (t : ℕ)
    (ht : 1 ≤ t) (hT : t < T) :
    (s, t) ∈ exceptions.toFinset ∨ Rejected (residual n s t) := by
  unfold tableRowOK at h
  have hit := List.all_eq_true.mp h t (List.mem_range.mpr hT)
  simp only [Nat.fastFib_eq, catalanValue_eq, decide_eq_true_eq] at hit
  rcases hit with hlo | hlo | hmem | hj | ⟨hlo, hhi, hmod⟩
  · omega
  · omega
  · exact Or.inl (List.mem_toFinset.mpr hmem)
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr ⟨factors.getD t 0, Nat.dvd_of_mod_eq_zero hmod, hlo, hhi⟩)

end HouZengCertificate
