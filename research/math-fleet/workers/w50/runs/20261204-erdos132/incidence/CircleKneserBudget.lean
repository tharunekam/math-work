import Mathlib

namespace Erdos132.CircleKneserBudget

/-- Arithmetic consequence of Kneser and the torsion count.
h is the circle occupancy, m the proposed distance deficit, d the
additive deficit, k and q the two coset counts, and E the old hits. -/
theorem square_root_deficit {h m d k q E : ℝ} (hp : 0<h) (mp : 1≤m)
    (md : m≤d) (dh : d≤h) (kp : 0≤k) (qp : 0≤q)
    (dk : d*k≤h) (dq : d*q≤2*h-d) (lower : h+m-d≤E) (upper : E≤22*k*q+1) :
    m*(m+21)≤44*h := by
  have dp : 0≤d := by linarith
  have m0 : 0≤m-1 := by linarith
  have first : h*(m-1)≤d*(h+m-1-d) := by
    nlinarith [mul_nonneg (show 0≤d-m+1 by linarith) (sub_nonneg.mpr dh)]
  have second : h*(m*(m-1))≤d^2*(h+m-1-d) := by
    calc
      h*(m*(m-1)) = m*(h*(m-1)) := by ring
      _ ≤ d*(h*(m-1)) := mul_le_mul_of_nonneg_right md (mul_nonneg hp.le m0)
      _ ≤ d*(d*(h+m-1-d)) := mul_le_mul_of_nonneg_left first dp
      _ = d^2*(h+m-1-d) := by ring
  have both : (d*k)*(d*q)≤h*(2*h-d) :=
    mul_le_mul dk dq (mul_nonneg dp qp) hp.le
  have third : d^2*(h+m-1-d)≤22*h*(2*h-m) := by
    calc
      d^2*(h+m-1-d) ≤ d^2*(22*k*q) := by gcongr; linarith
      _ = 22*((d*k)*(d*q)) := by ring
      _ ≤ 22*(h*(2*h-d)) := by gcongr
      _ ≤ 22*h*(2*h-m) := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr md)]
  have mulbound := second.trans third
  have result : h*(m*(m-1))≤h*(22*(2*h-m)) := by
    convert mulbound using 1 <;> ring
  have cancel : m*(m-1) ≤ 22*(2*h-m) := by
    by_contra! flip
    exact (not_lt_of_ge result) (mul_lt_mul_of_pos_left flip hp)
  linarith only [show m*(m+21)=m*(m-1)+22*m by ring,cancel]

/-- Saturated oriented chords force invariance under the corresponding rotation. -/
theorem preserves_of_full {α : Type*} [DecidableEq α] (B : Finset α) (r : α ↪ α)
    (full : B.card ≤ (B.filter fun x => r x∈B).card) : B.map r = B := by
  classical
  have eq : (B.filter fun x => r x∈B) = B :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) full
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have h : x∈B.filter (fun z => r z∈B) := by rw [eq]; exact hx
    exact (Finset.mem_filter.mp h).2
  · rw [Finset.card_map]

/-- Each frequent chord uses two rotation labels and four old-spoke incidences. -/
theorem frequent_square {h g k F : ℝ} (gp : 0≤g) (fp : 0≤F) (cosets : g*k=h)
    (ratios : 2*F≤g-1) (records : 4*F≤44*k) : F*(2*F+1)≤11*h := by
  have left : 2*F+1≤g := by linarith
  have right : F≤11*k := by linarith
  have both : (2*F+1)*F≤g*(11*k) := mul_le_mul left right fp gp
  nlinarith only [both,cosets]

#print axioms Erdos132.CircleKneserBudget.preserves_of_full
#print axioms Erdos132.CircleKneserBudget.square_root_deficit
#print axioms Erdos132.CircleKneserBudget.frequent_square

end Erdos132.CircleKneserBudget
