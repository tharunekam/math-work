import E128Session82f0.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0

def take001_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))

def take001_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take001_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell001 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (_h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (_h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (_h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (_h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ cut2 w) : Good w := by
  have h0 : 0 ≤ w 0 := hw _
  have h1 : 0 ≤ w 1 := hw _
  have h2 : 0 ≤ w 2 := hw _
  have h3 : 0 ≤ w 3 := hw _
  have h4 : 0 ≤ w 4 := hw _
  have h5 : 0 ≤ w 5 := hw _
  have h6 : 0 ≤ w 6 := hw _
  have h7 : 0 ≤ w 7 := hw _
  have h8 : 0 ≤ w 8 := hw _
  have h9 : 0 ≤ w 9 := hw _
  have h10 : 0 ≤ w 10 := hw _
  have h11 : 0 ≤ w 11 := hw _
  have h12 : 0 ≤ w 12 := hw _
  have hm0 : 0 ≤ mass w := by unfold mass; positivity
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f9 w))) + ((1 / 2 : ℝ) * (f12 w) + ((1 / 2 : ℝ) * ((-(cut1 w))) + (3 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut2 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take001_0 w i ∧ take001_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take001_0 w) = mass w / 2 := by
    norm_num [mass, take001_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f15 w) + ((1 / 2 : ℝ) * (cut2 w) + (3 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take001_1 w i ∧ take001_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take001_1 w) = mass w / 2 := by
    norm_num [mass, take001_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + ((1 / 2 : ℝ) * (f12 w) + (1 / 2 : ℝ) * (f16 w))) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * ((-(cut1 w))) + (3 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut2 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take001_2 w i ∧ take001_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take001_2 w) = mass w / 2 := by
    norm_num [mass, take001_2] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((103 / 625 : ℝ) * (energy (take001_0 w)) + ((3257 / 10000 : ℝ) * (energy (take001_1 w)) + (1019 / 2000 : ℝ) * (energy (take001_2 w)))) := by
    calc
      0 ≤ ((((((((697 / 5000 : ℝ) * ((w 1) * (f2 w)) + (3263 / 10000 : ℝ) * ((w 1) * (cut2 w))) + ((369 / 10000 : ℝ) * ((w 2) * (f2 w)) + ((443 / 625 : ℝ) * ((w 2) * (f19 w)) + (4103 / 10000 : ℝ) * ((w 3) * (f19 w))))) + (((263 / 1000 : ℝ) * ((w 4) * (f6 w)) + ((913 / 10000 : ℝ) * ((w 4) * (f19 w)) + (447 / 5000 : ℝ) * ((w 4) * (f20 w)))) + ((1889 / 10000 : ℝ) * ((w 4) * (cut2 w)) + ((111 / 5000 : ℝ) * ((w 8) * (f14 w)) + (393 / 2000 : ℝ) * ((w 9) * (cut0 w)))))) + ((((297 / 10000 : ℝ) * ((w 10) * (f10 w)) + (18 / 125 : ℝ) * ((w 10) * (f13 w))) + ((7123 / 10000 : ℝ) * ((w 11) * (f2 w)) + ((331 / 2000 : ℝ) * ((w 12) * (f13 w)) + (1563 / 10000 : ℝ) * ((f0 w) * (f13 w))))) + (((2143 / 10000 : ℝ) * ((f0 w) * (f14 w)) + ((2873 / 10000 : ℝ) * ((f1 w) * (f6 w)) + (741 / 2000 : ℝ) * ((f2 w) * (f3 w)))) + ((1997 / 10000 : ℝ) * ((f2 w) * (f5 w)) + ((2329 / 5000 : ℝ) * ((f2 w) * (f6 w)) + (388 / 625 : ℝ) * ((f2 w) * (f7 w))))))) + (((((11953 / 10000 : ℝ) * ((f2 w) * (f10 w)) + (2089 / 5000 : ℝ) * ((f2 w) * (f11 w))) + ((161 / 2000 : ℝ) * ((f2 w) * (f14 w)) + ((5473 / 5000 : ℝ) * ((f2 w) * (f18 w)) + (2591 / 10000 : ℝ) * ((f2 w) * (f19 w))))) + (((949 / 10000 : ℝ) * ((f2 w) * ((-(cut1 w)))) + ((6523 / 10000 : ℝ) * ((f3 w) * (f5 w)) + (27 / 200 : ℝ) * ((f3 w) * (cut0 w)))) + ((8319 / 10000 : ℝ) * ((f4 w) * (f6 w)) + ((29 / 40 : ℝ) * ((f4 w) * (f10 w)) + (379 / 2000 : ℝ) * ((f4 w) * (f20 w)))))) + ((((11 / 1000 : ℝ) * ((f5 w) * (f5 w)) + (2481 / 5000 : ℝ) * ((f5 w) * (f6 w))) + ((4 / 25 : ℝ) * ((f5 w) * (f7 w)) + ((2011 / 2000 : ℝ) * ((f5 w) * (f10 w)) + (2263 / 2500 : ℝ) * ((f5 w) * (f14 w))))) + (((117 / 125 : ℝ) * ((f5 w) * (f19 w)) + ((2113 / 5000 : ℝ) * ((f5 w) * (cut0 w)) + (2833 / 5000 : ℝ) * ((f6 w) * (f8 w)))) + ((1001 / 5000 : ℝ) * ((f6 w) * (f10 w)) + ((391 / 1000 : ℝ) * ((f6 w) * (f11 w)) + (1481 / 5000 : ℝ) * ((f6 w) * (f13 w)))))))) + ((((((801 / 1000 : ℝ) * ((f6 w) * (f14 w)) + (3321 / 2500 : ℝ) * ((f6 w) * (f18 w))) + ((3601 / 10000 : ℝ) * ((f6 w) * (cut0 w)) + ((5489 / 10000 : ℝ) * ((f7 w) * (f10 w)) + (77 / 1250 : ℝ) * ((f7 w) * (cut0 w))))) + (((1767 / 10000 : ℝ) * ((f8 w) * (f12 w)) + ((913 / 10000 : ℝ) * ((f8 w) * (f19 w)) + (1211 / 5000 : ℝ) * ((f8 w) * (f20 w)))) + ((509 / 5000 : ℝ) * ((f9 w) * (f10 w)) + ((207 / 5000 : ℝ) * ((f9 w) * (f20 w)) + (1703 / 10000 : ℝ) * ((f9 w) * (cut2 w)))))) + ((((8811 / 10000 : ℝ) * ((f10 w) * (f10 w)) + (813 / 10000 : ℝ) * ((f10 w) * (f12 w))) + ((2259 / 2500 : ℝ) * ((f10 w) * (f18 w)) + ((8607 / 10000 : ℝ) * ((f10 w) * (f19 w)) + (1099 / 10000 : ℝ) * ((f12 w) * (f13 w))))) + (((1229 / 5000 : ℝ) * ((f12 w) * (f15 w)) + ((27 / 200 : ℝ) * ((f12 w) * (f16 w)) + (3163 / 10000 : ℝ) * ((f12 w) * (f20 w)))) + ((2839 / 10000 : ℝ) * ((f12 w) * (cut2 w)) + ((3341 / 10000 : ℝ) * ((f13 w) * (f14 w)) + (889 / 5000 : ℝ) * ((f13 w) * (f17 w))))))) + (((((11 / 1000 : ℝ) * ((f13 w) * (f18 w)) + (4031 / 10000 : ℝ) * ((f13 w) * (f20 w))) + ((3341 / 10000 : ℝ) * ((f13 w) * (cut0 w)) + ((2249 / 10000 : ℝ) * ((f14 w) * (f14 w)) + (2609 / 2500 : ℝ) * ((f14 w) * (f17 w))))) + (((106 / 625 : ℝ) * ((f14 w) * (f18 w)) + ((3593 / 5000 : ℝ) * ((f14 w) * (cut0 w)) + (11 / 1000 : ℝ) * ((f15 w) * (f18 w)))) + ((13 / 200 : ℝ) * ((f15 w) * (f19 w)) + ((1473 / 10000 : ℝ) * ((f15 w) * (cut2 w)) + (6743 / 10000 : ℝ) * ((f16 w) * (f18 w)))))) + ((((207 / 5000 : ℝ) * ((f16 w) * (f20 w)) + (863 / 2500 : ℝ) * ((f17 w) * (f19 w))) + ((481 / 10000 : ℝ) * ((f17 w) * (f20 w)) + ((1473 / 10000 : ℝ) * ((f17 w) * (cut2 w)) + (3879 / 10000 : ℝ) * ((f18 w) * (f19 w))))) + (((783 / 10000 : ℝ) * ((f19 w) * (f20 w)) + ((5281 / 10000 : ℝ) * ((f20 w) * (cut0 w)) + (249 / 2500 : ℝ) * ((f20 w) * ((-(cut1 w)))))) + ((3947 / 5000 : ℝ) * ((cut0 w) * (cut2 w)) + ((5713 / 5000000 : ℝ) * (w 0 * w 0) + (5833 / 2500000 : ℝ) * (w 0 * w 1)))))))) + (((((((5913 / 2500000 : ℝ) * (w 0 * w 2) + (6003 / 2500000 : ℝ) * (w 0 * w 3)) + ((751 / 312500 : ℝ) * (w 0 * w 4) + ((5863 / 2500000 : ℝ) * (w 0 * w 5) + (5733 / 2500000 : ℝ) * (w 0 * w 6)))) + (((5913 / 2500000 : ℝ) * (w 0 * w 7) + ((5613 / 2500000 : ℝ) * (w 0 * w 8) + (5713 / 2500000 : ℝ) * (w 0 * w 9))) + ((3029 / 1250000 : ℝ) * (w 0 * w 10) + ((6063 / 2500000 : ℝ) * (w 0 * w 11) + (3049 / 1250000 : ℝ) * (w 0 * w 12))))) + ((((5953 / 5000000 : ℝ) * (w 1 * w 1) + (5783 / 2500000 : ℝ) * (w 1 * w 2)) + ((5873 / 2500000 : ℝ) * (w 1 * w 3) + ((2939 / 1250000 : ℝ) * (w 1 * w 4) + (5733 / 2500000 : ℝ) * (w 1 * w 5)))) + (((5603 / 2500000 : ℝ) * (w 1 * w 6) + ((5783 / 2500000 : ℝ) * (w 1 * w 7) + (5733 / 2500000 : ℝ) * (w 1 * w 8))) + ((5833 / 2500000 : ℝ) * (w 1 * w 9) + ((741 / 312500 : ℝ) * (w 1 * w 10) + (6183 / 2500000 : ℝ) * (w 1 * w 11)))))) + (((((373 / 156250 : ℝ) * (w 1 * w 12) + (6113 / 5000000 : ℝ) * (w 2 * w 2)) + ((5953 / 2500000 : ℝ) * (w 2 * w 3) + ((2979 / 1250000 : ℝ) * (w 2 * w 4) + (5813 / 2500000 : ℝ) * (w 2 * w 5)))) + (((5683 / 2500000 : ℝ) * (w 2 * w 6) + ((5613 / 2500000 : ℝ) * (w 2 * w 7) + (5813 / 2500000 : ℝ) * (w 2 * w 8))) + ((6163 / 2500000 : ℝ) * (w 2 * w 9) + ((2879 / 1250000 : ℝ) * (w 2 * w 10) + (6013 / 2500000 : ℝ) * (w 2 * w 11))))) + ((((1387 / 625000 : ℝ) * (w 2 * w 12) + (5793 / 5000000 : ℝ) * (w 3 * w 3)) + ((189 / 78125 : ℝ) * (w 3 * w 4) + ((5903 / 2500000 : ℝ) * (w 3 * w 5) + (5523 / 2500000 : ℝ) * (w 3 * w 6)))) + (((5703 / 2500000 : ℝ) * (w 3 * w 7) + ((5903 / 2500000 : ℝ) * (w 3 * w 8) + (6253 / 2500000 : ℝ) * (w 3 * w 9))) + ((731 / 312500 : ℝ) * (w 3 * w 10) + ((5853 / 2500000 : ℝ) * (w 3 * w 11) + (2819 / 1250000 : ℝ) * (w 3 * w 12))))))) + ((((((6303 / 5000000 : ℝ) * (w 4 * w 4) + (1477 / 625000 : ℝ) * (w 4 * w 5)) + ((2889 / 1250000 : ℝ) * (w 4 * w 6) + ((1427 / 625000 : ℝ) * (w 4 * w 7) + (1477 / 625000 : ℝ) * (w 4 * w 8)))) + (((3129 / 1250000 : ℝ) * (w 4 * w 9) + ((5853 / 2500000 : ℝ) * (w 4 * w 10) + (701 / 312500 : ℝ) * (w 4 * w 11))) + ((5643 / 2500000 : ℝ) * (w 4 * w 12) + ((6013 / 5000000 : ℝ) * (w 5 * w 5) + (6133 / 2500000 : ℝ) * (w 5 * w 6))))) + ((((5813 / 2500000 : ℝ) * (w 5 * w 7) + (6263 / 2500000 : ℝ) * (w 5 * w 8)) + ((5863 / 2500000 : ℝ) * (w 5 * w 9) + ((2979 / 1250000 : ℝ) * (w 5 * w 10) + (5713 / 2500000 : ℝ) * (w 5 * w 11)))) + (((1437 / 625000 : ℝ) * (w 5 * w 12) + ((6253 / 5000000 : ℝ) * (w 6 * w 6) + (5933 / 2500000 : ℝ) * (w 6 * w 7))) + ((6133 / 2500000 : ℝ) * (w 6 * w 8) + ((5733 / 2500000 : ℝ) * (w 6 * w 9) + (3039 / 1250000 : ℝ) * (w 6 * w 10)))))) + (((((5833 / 2500000 : ℝ) * (w 6 * w 11) + (3059 / 1250000 : ℝ) * (w 6 * w 12)) + ((6113 / 5000000 : ℝ) * (w 7 * w 7) + ((5813 / 2500000 : ℝ) * (w 7 * w 8) + (6413 / 2500000 : ℝ) * (w 7 * w 9)))) + (((2879 / 1250000 : ℝ) * (w 7 * w 10) + ((6013 / 2500000 : ℝ) * (w 7 * w 11) + (1387 / 625000 : ℝ) * (w 7 * w 12))) + ((6013 / 5000000 : ℝ) * (w 8 * w 8) + ((5363 / 2500000 : ℝ) * (w 8 * w 9) + (194 / 78125 : ℝ) * (w 8 * w 10))))) + ((((5963 / 2500000 : ℝ) * (w 8 * w 11) + ((781 / 312500 : ℝ) * (w 8 * w 12) + (6213 / 5000000 : ℝ) * (w 9 * w 9))) + ((363 / 156250 : ℝ) * (w 9 * w 10) + ((5813 / 2500000 : ℝ) * (w 9 * w 11) + (1337 / 625000 : ℝ) * (w 9 * w 12)))) + (((5903 / 5000000 : ℝ) * (w 10 * w 10) + ((2829 / 1250000 : ℝ) * (w 10 * w 11) + (5943 / 2500000 : ℝ) * (w 10 * w 12))) + ((5913 / 5000000 : ℝ) * (w 11 * w 11) + ((2849 / 1250000 : ℝ) * (w 11 * w 12) + (6483 / 5000000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take001_0, take001_1, take001_2] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take001_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take001_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take001_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  linarith only [average, bad0, bad1, bad2]
#print axioms cell001
end E128Session82f0
