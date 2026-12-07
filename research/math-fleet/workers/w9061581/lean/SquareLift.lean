import Mathlib
namespace W9061581
private theorem neighbor_eq_of_dvd {a n : ℕ}
    (hn : 0 < n) (hd : a ∣ n) (ht : n < 2 * a) : n = a := by
  obtain ⟨k, rfl⟩ := hd
  cases k with
  | zero => simp at hn
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      exfalso
      apply (fun h => (Nat.not_lt_of_ge h) ht)
      rw [Nat.mul_comm 2 a]
      exact Nat.mul_le_mul_left a (show 2 ≤ k.succ.succ by omega)
private theorem cancel_twice_odd (a j k : ℕ)
    (h : 2^(j+1) ∣ a * (2*(2*k+1))) : 2^j ∣ a := by
  obtain ⟨w, hw⟩ := h
  rw [pow_succ] at hw
  have he : a*(2*k+1) = 2^j*w := by nlinarith only [hw]
  have ho : Odd (2*k+1) := ⟨k, by omega⟩
  exact (ho.coprime_two_left.pow_left j).dvd_of_dvd_mul_right ⟨w, he⟩
private theorem pred_mul_succ (p : ℕ) (hp : 0 < p) :
    p^2-1 = (p-1)*(p+1) := by
  have he : (p-1)*(p+1)+1 = p^2 := by
    cases p with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  omega
theorem square_neighbor_pow_two (p x : ℕ) (hp : 3 ≤ p) (hodd : p%2=1)
    (lo : p+1 < 2^x) (hd : 2^x ∣ p^2-1) :
    ∃ j : ℕ, p+1=2^j ∨ p-1=2^j := by
  cases x with
  | zero => simp only [pow_zero] at lo; omega
  | succ j =>
    refine ⟨j, ?_⟩
    have hi : p+1 < 2^j*2 := by simpa only [pow_succ] using lo
    have hd' : 2^(j+1) ∣ (p-1)*(p+1) := by
      simpa only [pred_mul_succ p (by omega)] using hd
    by_cases h : p%4=1
    · right
      have hk : p+1=2*(2*(p/4)+1) := by omega
      have hm := cancel_twice_odd (p-1) j (p/4) (by rw [← hk]; exact hd')
      exact neighbor_eq_of_dvd (by omega) hm (by omega)
    · left
      have hk : p-1=2*(2*(p/4)+1) := by omega
      have hm := cancel_twice_odd (p+1) j (p/4) (by
        rw [← hk, Nat.mul_comm (p+1) (p-1)]
        exact hd')
      exact neighbor_eq_of_dvd (by omega) hm (by omega)
theorem square_lift_impossible (p x : ℕ) (hp : 3 ≤ p) (hodd : p%2=1)
    (lo : p+1 < 2^x) (hd : 2^x ∣ p^2-1)
    (lift : ∀ k : ℕ, p ∣ 2^k-1 → p^2 ∣ 2^k-1) : False := by
  obtain ⟨j, hm | hf⟩ := square_neighbor_pow_two p x hp hodd lo hd
  · have hM : 2^j-1=p := by omega
    have hh : p^2 ∣ p := by
      simpa only [hM] using lift j (by simpa only [hM] using dvd_refl p)
    have hb := Nat.le_of_dvd (by omega : 0 < p) hh
    nlinarith only [hb, hp, Nat.mul_le_mul_right p hp]
  · have hprod : (p-1)*(p-1) = p*(p-2)+1 := by
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, p=a+2 := ⟨p-2, by omega⟩
      have h1 : a + 2 - 1 = a+1 := by omega
      have h2 : a + 2 - 2 = a := by omega
      rw [h1, h2]
      ring
    have hpow : 2^(j+j)-1 = p*(p-2) := by
      rw [pow_add, ← hf, hprod]
      omega
    have hh : p^2 ∣ p*(p-2) := by
      have h := lift (j+j) (by rw [hpow]; exact dvd_mul_right p (p-2))
      simpa only [hpow] using h
    have pos : 0 < p*(p-2) := Nat.mul_pos (by omega) (by omega)
    have small : p*(p-2) < p^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos hh)) small

theorem square_ratio_gt (p c x : ℕ) (hp : 1 < p) (hc : c < p-1)
    (h : p^2-1 = 2^x*c) : p+1 < 2^x := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul_right c hn
  have h₂ := Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < p+1)
  rw [pred_mul_succ p (by omega), Nat.mul_comm (p-1) (p+1)] at h
  omega

theorem square_ratio_lift_impossible (p c x : ℕ) (hp : 3 ≤ p)
    (hodd : p%2=1) (hc : c < p-1) (h : p^2-1 = 2^x*c)
    (lift : ∀ k : ℕ, p ∣ 2^k-1 → p^2 ∣ 2^k-1) : False :=
  square_lift_impossible p x hp hodd (square_ratio_gt p c x (by omega) hc h) ⟨c,h⟩ lift
end W9061581
#print axioms W9061581.square_ratio_lift_impossible
