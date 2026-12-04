import Mathlib

namespace VegaSparseHalfCertificate

/-- A monotone region for the cost of a half supported on a bipartite component,
an isolated pivot-neighbor class, and an isolated filler class. -/
theorem two_component_cost_le
    (a b c d a₀ b₀ c₀ d₀ : ℝ)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (hc₀ : 0 ≤ c₀) (hbc : b₀ ≤ c₀) (hac : a ≤ c)
    (hcrit : (1 : ℝ) / 2 ≤ a₀ + b₀ + 2 * c₀ + d₀) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀)) := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hcb : 0 ≤ c - b₀ := sub_nonneg.mpr (le_trans hbc hc)
  have hcn : 0 ≤ c := le_trans hc₀ hc
  have hda : 0 ≤ a - a₀ := sub_nonneg.mpr ha
  have hdb : 0 ≤ b - b₀ := sub_nonneg.mpr hb
  have hdc : 0 ≤ c - c₀ := sub_nonneg.mpr hc
  have hdd : 0 ≤ d - d₀ := sub_nonneg.mpr hd
  have he : 0 ≤ a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2 :=
    sub_nonneg.mpr hcrit
  have hid :
      (2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀))) -
        (2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d))) =
      2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by ring
  have hnonneg :
      0 ≤ 2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by positivity
  linarith

theorem two_component_cost_le_23_625
    (a b c d : ℝ)
    (ha : (2 : ℝ) / 25 ≤ a) (hb : (2 : ℝ) / 25 ≤ b)
    (hc : (3 : ℝ) / 25 ≤ c) (hd : (3 : ℝ) / 25 ≤ d)
    (hac : a ≤ c) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      (23 : ℝ) / 625 := by
  calc
    _ ≤ 2 * ((2 : ℝ) / 25) * ((2 : ℝ) / 25) +
        2 * ((3 : ℝ) / 25) *
          ((1 : ℝ) / 2 -
            ((2 : ℝ) / 25 + (2 : ℝ) / 25 + (3 : ℝ) / 25 + (3 : ℝ) / 25)) :=
      two_component_cost_le a b c d _ _ _ _ ha hb hc hd
        (by norm_num) (by norm_num) hac (by norm_num)
    _ = _ := by norm_num

end VegaSparseHalfCertificate

namespace VegaSparseHalfCertificate

/-- Linear elimination of the two independently clipped lower thresholds. -/
theorem clipped_pair_threshold_le
    (a b t : ℝ)
    (ht : (1 : ℝ)/10 ≤ t)
    (hat : (3 : ℝ)/10 ≤ a+2*t)
    (hbt : (3 : ℝ)/10 ≤ b+2*t)
    (habt : (2 : ℝ)/5 ≤ a+b+2*t) :
    (1 : ℝ)/5 - (min a ((1 : ℝ)/10) + min b ((1 : ℝ)/10))/2 ≤ t := by
  by_cases ha : a ≤ (1 : ℝ)/10
  · by_cases hb : b ≤ (1 : ℝ)/10
    · rw [min_eq_left ha, min_eq_left hb]
      linarith only [habt]
    · have hb' : (1 : ℝ)/10 ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_left ha, min_eq_right hb']
      linarith only [hat]
  · have ha' : (1 : ℝ)/10 ≤ a := le_of_lt (lt_of_not_ge ha)
    by_cases hb : b ≤ (1 : ℝ)/10
    · rw [min_eq_right ha', min_eq_left hb]
      linarith only [hbt]
    · have hb' : (1 : ℝ)/10 ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_right ha', min_eq_right hb']
      linarith only [ht]

/-- A larger linear sufficient region obtained by clipping the first two
aggregate masses separately. It contains the symmetric-threshold continuum. -/
theorem two_component_cost_le_clipped_pair
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hacross : (3 : ℝ)/10 ≤ a+2*c)
    (hbcross : (3 : ℝ)/10 ≤ b+2*c)
    (habc : (2 : ℝ)/5 ≤ a+b+2*c)
    (hadcross : (3 : ℝ)/10 ≤ a+2*d)
    (hbdcross : (3 : ℝ)/10 ≤ b+2*d)
    (habd : (2 : ℝ)/5 ≤ a+b+2*d)
    (hac : a ≤ c) :
    2*a*b + 2*c*((1 : ℝ)/2-(a+b+c+d)) ≤ (1 : ℝ)/25 := by
  let x : ℝ := min a ((1 : ℝ)/10)
  let y : ℝ := min b ((1 : ℝ)/10)
  have hx0 : 0 ≤ x := le_min ha (by norm_num)
  have hy0 : 0 ≤ y := le_min hb (by norm_num)
  have hxa : x ≤ a := min_le_left _ _
  have hyb : y ≤ b := min_le_left _ _
  have hx10 : x ≤ (1 : ℝ)/10 := min_le_right _ _
  have hy10 : y ≤ (1 : ℝ)/10 := min_le_right _ _
  have hxc : (1 : ℝ)/5-(x+y)/2 ≤ c :=
    clipped_pair_threshold_le a b c hc hacross hbcross habc
  have hxd : (1 : ℝ)/5-(x+y)/2 ≤ d :=
    clipped_pair_threshold_le a b d hd hadcross hbdcross habd
  have hbase : 0 ≤ (1 : ℝ)/5-(x+y)/2 := by
    linarith only [hx10, hy10]
  have horder : y ≤ (1 : ℝ)/5-(x+y)/2 := by
    linarith only [hx10, hy10]
  have hcrit : (1 : ℝ)/2 ≤
      x+y+2*((1 : ℝ)/5-(x+y)/2)+((1 : ℝ)/5-(x+y)/2) := by
    linarith only [hx10, hy10]
  have hmono := two_component_cost_le a b c d
    x y ((1 : ℝ)/5-(x+y)/2) ((1 : ℝ)/5-(x+y)/2)
    hxa hyb hxc hxd hbase horder hac hcrit
  have hgapx : 0 ≤ x*((1 : ℝ)/10-y) :=
    mul_nonneg hx0 (sub_nonneg.mpr hy10)
  have hgapy : 0 ≤ y*((1 : ℝ)/10-x) :=
    mul_nonneg hy0 (sub_nonneg.mpr hx10)
  nlinarith only [hmono, hgapx, hgapy]

end VegaSparseHalfCertificate

namespace VegaSparseHalfCertificate

/-- The two bipartite shores are interchangeable, so the oriented clipped
certificate applies whenever their smaller mass is at most the pivot-neighbor
mass. This is the exact orientation-deduplicated search interface. -/
theorem two_component_cost_le_clipped_pair_min
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hacross : (3 : ℝ)/10 ≤ a+2*c)
    (hbcross : (3 : ℝ)/10 ≤ b+2*c)
    (habc : (2 : ℝ)/5 ≤ a+b+2*c)
    (hadcross : (3 : ℝ)/10 ≤ a+2*d)
    (hbdcross : (3 : ℝ)/10 ≤ b+2*d)
    (habd : (2 : ℝ)/5 ≤ a+b+2*d)
    (hmin : min a b ≤ c) :
    2*a*b + 2*c*((1 : ℝ)/2-(a+b+c+d)) ≤ (1 : ℝ)/25 := by
  rcases le_total a b with hab | hba
  · have hac : a ≤ c := by simpa only [min_eq_left hab] using hmin
    exact two_component_cost_le_clipped_pair a b c d ha hb hc hd
      hacross hbcross habc hadcross hbdcross habd hac
  · have hbc : b ≤ c := by simpa only [min_eq_right hba] using hmin
    have h := two_component_cost_le_clipped_pair b a c d hb ha hc hd
      hbcross hacross (by linarith only [habc])
      hbdcross hadcross (by linarith only [habd]) hbc
    nlinarith only [h]

end VegaSparseHalfCertificate
