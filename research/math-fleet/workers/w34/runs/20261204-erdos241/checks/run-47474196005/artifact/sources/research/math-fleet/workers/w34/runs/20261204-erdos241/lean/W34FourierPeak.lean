import W34OccupiedArc

/-! # Fourier amplitude of integer labels and the mass captured by a short arc -/

namespace W34FourierPeak

open W34OccupiedArc

noncomputable def fourierSum (A : Finset ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ A, Complex.exp (((2 * Real.pi * ((a:ℝ)*θ) : ℝ) : ℂ) * Complex.I)

theorem project_fourier (A : Finset ℕ) (θ : ℝ) :
    ∃ β : ℝ, ∑ a ∈ A, Real.cos (2*Real.pi*((a:ℝ)*θ-β)) = ‖fourierSum A θ‖ := by
  let z := fourierSum A θ
  let β := z.arg / (2*Real.pi)
  have hβ : 2*Real.pi*β = z.arg := by dsimp [β]; field_simp
  have hr : z.re = ∑ a ∈ A, Real.cos (2*Real.pi*((a:ℝ)*θ)) := by
    simp only [z, fourierSum, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  have hi : z.im = ∑ a ∈ A, Real.sin (2*Real.pi*((a:ℝ)*θ)) := by
    simp only [z, fourierSum, Complex.im_sum, Complex.exp_ofReal_mul_I_im]
  refine ⟨β,?_⟩
  calc
    _ = (∑ a ∈ A, Real.cos (2*Real.pi*((a:ℝ)*θ))) * Real.cos z.arg +
        (∑ a ∈ A, Real.sin (2*Real.pi*((a:ℝ)*θ))) * Real.sin z.arg := by
          simp only [mul_sub, hβ, Real.cos_sub, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ‖z‖ := by
      rw [← hr, ← hi, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
      have h := Real.sin_sq_add_cos_sq z.arg
      linear_combination ‖z‖ * h

theorem round_cos_deficit (x : ℝ) :
    8*|x-(round x:ℝ)|^2 ≤ 1 - Real.cos (2*Real.pi*x) := by
  let t := x-(round x:ℝ)
  have ht : |t| ≤ 1/2 := abs_sub_round x
  have hp : 0 < Real.pi := Real.pi_pos
  have hb : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos hp] at hs
  have hcancel : 2/Real.pi*(Real.pi*|t|) = 2*|t| := by field_simp
  rw [hcancel] at hs
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2*|t|) hs
  have hper : Real.cos (2*Real.pi*t) = Real.cos (2*Real.pi*x) := by
    dsimp [t]
    rw [mul_sub, mul_comm (2*Real.pi) (round x:ℝ), Real.cos_sub_int_mul_two_pi]
  change 8*|t|^2 ≤ _
  rw [← hper, mul_assoc 2 Real.pi t, Real.cos_two_mul_eq_one_sub]
  rw [← sq, ← sq, sq_abs] at hsq
  nlinarith only [hsq]

theorem captured_arc (A : Finset ℕ) (θ δ : ℝ) (hd : 0 ≤ δ) :
    ∃ (β : ℝ) (D : Finset ℕ), D ⊆ A ∧ (∀ a : ℕ, a ∈ D → inArc θ β δ (a : ℤ)) ∧
      8*δ^2*((A.card:ℝ)-(D.card:ℝ)) ≤ (A.card:ℝ)-‖fourierSum A θ‖ := by
  classical
  obtain ⟨β,hβ⟩ := project_fourier A θ
  let D : Finset ℕ := A.filter (fun a : ℕ => inArc θ β δ (a : ℤ))
  have hD : D ⊆ A := Finset.filter_subset _ _
  let g := fun a : ℕ => 1-Real.cos (2*Real.pi*((a:ℝ)*θ-β))
  have hgood : ∀ a : ℕ, a ∈ D → inArc θ β δ (a : ℤ) := fun _ ha => (Finset.mem_filter.mp ha).2
  refine ⟨β,D,hD,hgood,?_⟩
  have hbad (a : ℕ) (ha : a ∈ A \ D) : 8*δ^2 ≤ g a := by
    let x := (a:ℝ)*θ-β
    have hm := Finset.mem_sdiff.mp ha
    have hn : ¬ inArc θ β δ a := fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1,h⟩)
    have ht : δ ≤ |x-(round x:ℝ)| := le_of_not_ge (fun h => hn ⟨round x,by simpa [x] using h⟩)
    have hsq := mul_self_le_mul_self hd ht
    have hc := round_cos_deficit x
    change 8 * δ^2 ≤ 1 - Real.cos (2*Real.pi*x)
    nlinarith only [hsq,hc]
  have hcap := Finset.sum_le_sum hbad
  have hsum : ∑ a ∈ A \ D, g a ≤ ∑ a ∈ A, g a :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun a _ _ => sub_nonneg.mpr (Real.cos_le_one _))
  have hc : ((A \ D).card:ℝ) = (A.card:ℝ) - (D.card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hD, Nat.cast_sub (Finset.card_le_card hD)]
  have htotal : ∑ a ∈ A, g a = (A.card:ℝ)-‖fourierSum A θ‖ := by
    simp [g, Finset.sum_sub_distrib, hβ]
  calc
    _ = ∑ _a ∈ A \ D, 8*δ^2 := by simp [← hc, mul_comm]
    _ ≤ ∑ a ∈ A \ D, g a := hcap
    _ ≤ _ := hsum.trans htotal.le

end W34FourierPeak
