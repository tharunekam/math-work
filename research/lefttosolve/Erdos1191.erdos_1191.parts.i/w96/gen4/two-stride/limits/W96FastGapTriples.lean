import FormalConjecturesUtil

/-! Sidon uniqueness restricts three consecutive gaps with bounded lower endpoints. -/

namespace W96FastGapTriples

/-- Two different translates of the same two distinct coordinates cannot both
lie in a Sidon set. -/
theorem translation_unique {A : Set ℕ} (sid : IsSidon A) {n m a b : ℕ} (ne : a ≠ b)
    (hna : n+a ∈ A) (hnb : n+b ∈ A) (hma : m+a ∈ A) (hmb : m+b ∈ A) : n = m := by
  rcases sid _ hna _ hma _ hmb _ hnb (by omega) with h | h <;> omega

/-- The three larger endpoints with the indicated starting gap and three lower marks. -/
def High (A : Set ℕ) (n : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  n+v.1 ∈ A ∧ n+(v.2.1+1) ∈ A ∧ n+(v.2.2+2) ∈ A

/-- A fixed triple of lower marks can witness consecutive gaps at only one start. -/
theorem start_unique {A : Set ℕ} (sid : IsSidon A) {n m : ℕ} {v : ℕ × ℕ × ℕ}
    (ha : v.1 ∈ A) (hb : v.2.1 ∈ A) (hc : v.2.2 ∈ A) (hn : High A n v) (hm : High A m v) :
    n = m := by
  by_cases ab : v.1 = v.2.1+1
  · by_cases ac : v.1 = v.2.2+2
    · rcases sid _ ha _ hb _ hc _ hb (by omega) with h | h <;> omega
    · exact translation_unique sid ac hn.1 hn.2.2 hm.1 hm.2.2
  · exact translation_unique sid ab hn.1 hn.2.1 hm.1 hm.2.1

/-- If all three lower endpoints must come from F, at most |F|³ distinct gap
starts can qualify in the entire ruler, independently of the horizon. -/
theorem card_starts_le {A : Set ℕ} (sid : IsSidon A) (F N : Finset ℕ)
    (low : (F : Set ℕ) ⊆ A)
    (existsTriple : ∀ n ∈ N, ∃ v ∈ F ×ˢ (F ×ˢ F), High A n v) : N.card ≤ F.card^3 := by
  classical
  let key (u : {n // n ∈ N}) := (existsTriple u.1 u.2).choose
  have spec (u : {n // n ∈ N}) : key u ∈ F ×ˢ (F ×ˢ F) ∧ High A u.1 (key u) :=
    (existsTriple u.1 u.2).choose_spec
  have count : N.attach.card ≤ (F ×ˢ (F ×ˢ F)).card := by
    apply Finset.card_le_card_of_injOn key
    · intro u _
      exact (spec u).1
    · intro u _ w _ hw
      have mem := Finset.mem_product.mp (spec u).1
      have tail := Finset.mem_product.mp mem.2
      apply Subtype.ext
      exact start_unique sid (low mem.1) (low tail.1) (low tail.2) (spec u).2
        (hw.symm ▸ (spec w).2)
  rw [Finset.card_attach, Finset.card_product, Finset.card_product] at count
  exact count.trans_eq (by ring)

end W96FastGapTriples
