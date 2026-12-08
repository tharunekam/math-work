import Mathlib

namespace W163.AdaptiveSwitchBarrier

theorem uniqueOpposite {E D : Type*} (dir : E → D)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c)
    (hdb : dir a = dir b) (hdc : dir a = dir c)
    (hcap : ∀ x y z : E, dir x = dir y → dir x = dir z →
      x = y ∨ x = z ∨ y = z) : b = c := by
  rcases hcap a b c hdb hdc with h | h | h
  · exact (hab h).elim
  · exact (hac h).elim
  · exact h

def splitCode {L A B : Type*} (same : L → Bool) (triple : L → A)
    (pair : L → B) (x : L) : A ⊕ B :=
  if same x then Sum.inl (triple x) else Sum.inr (pair x)

theorem splitInjective {L A B : Type*} (same : L → Bool)
    (triple : L → A) (pair : L → B)
    (ht : ∀ x y, same x = true → same y = true → triple x = triple y → x = y)
    (hp : ∀ x y, same x = false → same y = false → pair x = pair y → x = y) :
    Function.Injective (splitCode same triple pair) := by
  intro x y h
  cases hx : same x <;> cases hy : same y
  · apply hp x y hx hy
    simpa [splitCode, hx, hy] using h
  · simp [splitCode, hx, hy] at h
  · simp [splitCode, hx, hy] at h
  · apply ht x y hx hy
    simpa [splitCode, hx, hy] using h

theorem sharedLabelBudget {L A B : Type*} [Fintype L] [Fintype A] [Fintype B]
    (same : L → Bool) (triple : L → A) (pair : L → B)
    (ht : ∀ x y, same x = true → same y = true → triple x = triple y → x = y)
    (hp : ∀ x y, same x = false → same y = false → pair x = pair y → x = y) :
    Fintype.card L ≤ Fintype.card A + Fintype.card B := by
  have h := Fintype.card_le_of_injective
    (splitCode same triple pair) (splitInjective same triple pair ht hp)
  simpa only [Fintype.card_sum] using h

#print axioms uniqueOpposite
#print axioms splitInjective
#print axioms sharedLabelBudget

-- Exact polynomial division needed for the witness-triple geometric sum.
theorem cubicFactor (v : ℤ) :
    v*(v-1)*(v-2) = 6+(v-3)*(v^2+2) := by ring

theorem cubicUpper (v k : ℤ) (hv : 3 ≤ v) (hk : v ≤ k) :
    v*(v-1)*(v-2) ≤ 6+(v-3)*(k^2+2) := by
  have ha : 0 ≤ k-v := by omega
  have hb : 0 ≤ k+v := by omega
  have hc : v^2 ≤ k^2 := by nlinarith [mul_nonneg ha hb]
  have hd : 0 ≤ v-3 := by omega
  have he : v^2+2 ≤ k^2+2 := by omega
  rw [cubicFactor]
  exact add_le_add_left (mul_le_mul_of_nonneg_left he hd) 6

#print axioms cubicFactor
#print axioms cubicUpper

end W163.AdaptiveSwitchBarrier
