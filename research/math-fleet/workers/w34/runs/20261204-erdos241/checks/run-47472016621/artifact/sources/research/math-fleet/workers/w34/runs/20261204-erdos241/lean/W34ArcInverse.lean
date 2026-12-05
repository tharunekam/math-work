import W34StripCollinearity
import Mathlib.Data.Int.GCD

/-! # A bounded rational slope for a dense set of integer phases -/

namespace W34ArcInverse

open W34StripCollinearity W34OccupiedArc

theorem primitive_direction {x y : ℤ} (hx : 0 < x) :
    ∃ q b g : ℤ, 0 < q ∧ 0 < g ∧ IsCoprime q b ∧ x=q*g ∧ y=b*g := by
  let g : ℤ := Int.gcd x y
  have hg : 0 < g := by
    dsimp [g]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left y (ne_of_gt hx)
  obtain ⟨q,hq⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  change x=g*q at hq
  change y=g*b at hb
  have hqp : 0 < q := by
    by_contra! hn
    exact (not_le_of_gt hx) (hq.trans_le (mul_nonpos_of_nonneg_of_nonpos hg.le hn))
  refine ⟨q,b,g,hqp,hg,?_,hq.trans (mul_comm _ _),hb.trans (mul_comm _ _)⟩
  refine ⟨Int.gcdA x y,Int.gcdB x y,?_⟩
  apply mul_left_cancel₀ (ne_of_gt hg)
  calc
    g*(Int.gcdA x y*q+Int.gcdB x y*b) = x*Int.gcdA x y + y*Int.gcdB x y := by
      linear_combination -(Int.gcdA x y)*hq - (Int.gcdB x y)*hb
    _ = g*1 := by rw [mul_one]; exact (Int.gcd_eq_gcd_ab x y).symm

theorem dense_integer_arc {T : Finset ℤ} {L U : ℤ} {θ β d : ℝ}
    (hcard : 2 ≤ T.card) (hbox : T ⊆ Finset.Icc L U)
    (hd : 0 ≤ d) (hA : ∀ t ∈ T, inArc θ β d t)
    (hm : 12*((U:ℝ)-L)*d < (T.card:ℝ)) :
    ∃ q b : ℤ, 0 < q ∧ IsCoprime q b ∧ (∀ s ∈ T, ∀ t ∈ T, q ∣ t-s) ∧
      q*((T.card:ℤ)-1) ≤ U-L ∧ ((T.card:ℝ)-1)*|(q:ℝ)*θ-b| ≤ 2*d := by
  classical
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let lo := T.min' hne
  let hi := T.max' hne
  have hLo : lo ∈ T := Finset.min'_mem _ _
  have hHi : hi ∈ T := Finset.max'_mem _ _
  have hbounds (t : ℤ) (ht : t ∈ T) : lo ≤ t ∧ t ≤ hi :=
    ⟨Finset.min'_le _ _ ht,Finset.le_max' _ _ ht⟩
  have hp : lo < hi := by
    by_contra! h
    have one : T.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      have hx' := hbounds x hx
      have hy' := hbounds y hy
      omega)
    omega
  let z := fun t : ℤ => if h : t ∈ T then Classical.choose (hA t h) else 0
  have hz (t : ℤ) (ht : t ∈ T) : |(t:ℝ)*θ-β-z t| ≤ d := by
    simpa only [z,dif_pos ht] using Classical.choose_spec (hA t ht)
  obtain ⟨q,b,g,hq,hg,hc,hx,hy⟩ := primitive_direction (y := z hi-z lo) (sub_pos.mpr hp)
  have he : lo+q*g=hi := by omega
  have he' : z lo+b*g=z hi := by omega
  have hLo' := (Finset.mem_Icc.mp (hbox hLo)).1
  have hHi' := (Finset.mem_Icc.mp (hbox hHi)).2
  have hs : q*g ≤ U-L := by omega
  have hs' : (q:ℝ)*g ≤ (U:ℝ)-L := by exact_mod_cast hs
  have hmany : 12*(q:ℝ)*g*d < (T.card:ℝ) := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hs' hd]
  have hhi : |((lo:ℝ)+q*g)*θ-β-((z lo:ℝ)+b*g)| ≤ d := by
    have e : (lo:ℝ)+q*g=(hi:ℝ) := by exact_mod_cast he
    have e' : (z lo:ℝ)+b*g=(z hi:ℝ) := by exact_mod_cast he'
    rw [e,e']
    exact hz hi hHi
  have hinterval (t : ℤ) (ht : t ∈ T) : lo ≤ t ∧ t ≤ lo+q*g := by
    rw [he]
    exact hbounds t ht
  obtain ⟨hcon,hsize,hdrift⟩ := dense_strip_inverse z hc hq hg hd hinterval
    (hz lo hLo) hhi hz hmany
  have hk : (T.card:ℤ)-1 ≤ g := by omega
  have hk' : (T.card:ℝ)-1 ≤ (g:ℝ) := by exact_mod_cast hk
  exact ⟨q,b,hq,hc,hcon,(mul_le_mul_of_nonneg_left hk hq.le).trans hs,
    (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans hdrift⟩

end W34ArcInverse
