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

def take003_0 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))

def take003_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take003_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell003 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h36 : 0 ≤ (-(cut2 w)))
    (_h37 : 0 ≤ (-(cut3 w)))
    (_h38 : 0 ≤ cut4 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f6 w)) + (2 * (f7 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f13 w)))) + (((1 / 2 : ℝ) * (f15 w) + ((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (f19 w))) + (cut4 w + ((1 / 2 : ℝ) * (w 5) + (1 / 50 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f10 w)) + ((f19 w + (-(cut2 w))) + (cut4 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take003_0 w i ∧ take003_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take003_0 w) = mass w / 2 := by
    norm_num [mass, take003_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + f6 w) + (2 * (f7 w) + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f16 w) + f19 w) + ((1 / 2 : ℝ) * (f20 w) + ((3 / 2 : ℝ) * (cut4 w) + (1 / 50 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take003_1 w i ∧ take003_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take003_1 w) = mass w / 2 := by
    norm_num [mass, take003_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f8 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f17 w))) + (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (cut4 w)) + ((1 / 2 : ℝ) * (w 2) + (3 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take003_2 w i ∧ take003_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take003_2 w) = mass w / 2 := by
    norm_num [mass, take003_2] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((429 / 1000 : ℝ) * (energy (take003_0 w)) + ((107 / 250 : ℝ) * (energy (take003_1 w)) + (143 / 1000 : ℝ) * (energy (take003_2 w)))) := by
    calc
      0 ≤ ((((((((99 / 1000 : ℝ) * ((w 0) * (f6 w)) + (3 / 100 : ℝ) * ((w 0) * (f20 w))) + ((949 / 1000 : ℝ) * ((w 2) * (f2 w)) + ((159 / 500 : ℝ) * ((w 2) * (f7 w)) + (13 / 50 : ℝ) * ((w 2) * (f18 w))))) + (((1177 / 1000 : ℝ) * ((w 2) * (f19 w)) + (27 / 200 : ℝ) * ((w 2) * (f20 w))) + ((379 / 1000 : ℝ) * ((w 4) * (f6 w)) + ((199 / 500 : ℝ) * ((w 4) * (f7 w)) + (16 / 125 : ℝ) * ((w 5) * (f6 w)))))) + ((((143 / 500 : ℝ) * ((w 5) * (cut0 w)) + (23 / 250 : ℝ) * ((w 6) * (f2 w))) + ((159 / 500 : ℝ) * ((w 6) * (f7 w)) + ((9 / 500 : ℝ) * ((w 6) * (f18 w)) + (51 / 100 : ℝ) * ((w 6) * (cut4 w))))) + (((499 / 1000 : ℝ) * ((w 8) * (f2 w)) + (77 / 1000 : ℝ) * ((w 8) * (f6 w))) + ((99 / 500 : ℝ) * ((w 9) * (f6 w)) + ((377 / 1000 : ℝ) * ((w 9) * (f20 w)) + (93 / 200 : ℝ) * ((w 10) * (f7 w))))))) + (((((1 / 40 : ℝ) * ((w 10) * (f10 w)) + (53 / 200 : ℝ) * ((w 12) * (f2 w))) + ((3 / 100 : ℝ) * ((w 12) * (f20 w)) + ((17 / 500 : ℝ) * ((f0 w) * (f19 w)) + (121 / 1000 : ℝ) * ((f1 w) * (f20 w))))) + (((117 / 200 : ℝ) * ((f2 w) * (f4 w)) + (41 / 250 : ℝ) * ((f2 w) * (f5 w))) + ((71 / 250 : ℝ) * ((f2 w) * (f9 w)) + ((31 / 250 : ℝ) * ((f2 w) * (f11 w)) + (9 / 50 : ℝ) * ((f2 w) * (f17 w)))))) + ((((21 / 1000 : ℝ) * ((f2 w) * (f19 w)) + (7 / 40 : ℝ) * ((f3 w) * (f7 w))) + ((23 / 200 : ℝ) * ((f3 w) * (f14 w)) + ((4 / 125 : ℝ) * ((f3 w) * (f18 w)) + (16 / 125 : ℝ) * ((f3 w) * (f20 w))))) + (((571 / 1000 : ℝ) * ((f4 w) * (f10 w)) + ((261 / 500 : ℝ) * ((f5 w) * (f10 w)) + (71 / 250 : ℝ) * ((f5 w) * (f19 w)))) + ((99 / 1000 : ℝ) * ((f6 w) * (f8 w)) + ((9 / 125 : ℝ) * ((f6 w) * (f11 w)) + (93 / 250 : ℝ) * ((f6 w) * (f17 w)))))))) + ((((((6 / 25 : ℝ) * ((f6 w) * (f18 w)) + (87 / 1000 : ℝ) * ((f6 w) * (cut0 w))) + ((7 / 50 : ℝ) * ((f6 w) * ((-(cut2 w)))) + ((11 / 40 : ℝ) * ((f7 w) * (f9 w)) + (183 / 1000 : ℝ) * ((f7 w) * (f14 w))))) + (((841 / 500 : ℝ) * ((f7 w) * (f17 w)) + (79 / 500 : ℝ) * ((f7 w) * (f19 w))) + ((409 / 1000 : ℝ) * ((f8 w) * (f18 w)) + ((3 / 20 : ℝ) * ((f8 w) * (f20 w)) + (13 / 250 : ℝ) * ((f9 w) * (f18 w)))))) + ((((33 / 1000 : ℝ) * ((f9 w) * (f19 w)) + (43 / 1000 : ℝ) * ((f9 w) * (cut4 w))) + ((82 / 125 : ℝ) * ((f10 w) * (f10 w)) + ((143 / 500 : ℝ) * ((f10 w) * (f12 w)) + (121 / 200 : ℝ) * ((f10 w) * (f14 w))))) + (((29 / 100 : ℝ) * ((f10 w) * (f19 w)) + ((93 / 500 : ℝ) * ((f10 w) * ((-(cut3 w)))) + (1 / 40 : ℝ) * ((f10 w) * (cut4 w)))) + ((7 / 100 : ℝ) * ((f13 w) * (f14 w)) + ((857 / 1000 : ℝ) * ((f13 w) * (f17 w)) + (7 / 100 : ℝ) * ((f14 w) * (f15 w))))))) + (((((1499 / 1000 : ℝ) * ((f14 w) * ((-(cut2 w)))) + (587 / 1000 : ℝ) * ((f14 w) * ((-(cut3 w))))) + ((56 / 125 : ℝ) * ((f15 w) * (f18 w)) + ((597 / 1000 : ℝ) * ((f17 w) * (f18 w)) + (109 / 250 : ℝ) * ((f17 w) * (f20 w))))) + (((387 / 500 : ℝ) * ((f17 w) * (cut4 w)) + (37 / 100 : ℝ) * ((f18 w) * ((-(cut1 w))))) + ((443 / 1000 : ℝ) * ((f18 w) * ((-(cut2 w)))) + ((21 / 1000 : ℝ) * ((f19 w) * (f19 w)) + (571 / 1000 : ℝ) * ((f19 w) * ((-(cut1 w)))))))) + ((((203 / 1000 : ℝ) * ((cut0 w) * (cut4 w)) + (1001 / 1000 : ℝ) * (((-(cut2 w))) * (cut4 w))) + ((153 / 250 : ℝ) * (((-(cut3 w))) * (cut4 w)) + ((163 / 78125 : ℝ) * (w 0 * w 0) + (5841 / 1250000 : ℝ) * (w 0 * w 1)))) + (((1629 / 312500 : ℝ) * (w 0 * w 2) + ((3733 / 625000 : ℝ) * (w 0 * w 3) + (1729 / 312500 : ℝ) * (w 0 * w 4))) + ((7391 / 1250000 : ℝ) * (w 0 * w 5) + ((2079 / 312500 : ℝ) * (w 0 * w 6) + (4083 / 625000 : ℝ) * (w 0 * w 7)))))))) + (((((((9591 / 1250000 : ℝ) * (w 0 * w 8) + (1679 / 312500 : ℝ) * (w 0 * w 9)) + ((7991 / 1250000 : ℝ) * (w 0 * w 10) + ((4533 / 625000 : ℝ) * (w 0 * w 11) + (6441 / 1250000 : ℝ) * (w 0 * w 12)))) + (((3233 / 1250000 : ℝ) * (w 1 * w 1) + (7141 / 1250000 : ℝ) * (w 1 * w 2)) + ((6841 / 1250000 : ℝ) * (w 1 * w 3) + ((7541 / 1250000 : ℝ) * (w 1 * w 4) + (501 / 78125 : ℝ) * (w 1 * w 5))))) + ((((7691 / 1250000 : ℝ) * (w 1 * w 6) + (7541 / 1250000 : ℝ) * (w 1 * w 7)) + ((1277 / 156250 : ℝ) * (w 1 * w 8) + ((6091 / 1250000 : ℝ) * (w 1 * w 9) + (3683 / 625000 : ℝ) * (w 1 * w 10)))) + (((8441 / 1250000 : ℝ) * (w 1 * w 11) + (727 / 156250 : ℝ) * (w 1 * w 12)) + ((977 / 312500 : ℝ) * (w 2 * w 2) + ((1879 / 312500 : ℝ) * (w 2 * w 3) + (1027 / 156250 : ℝ) * (w 2 * w 4)))))) + (((((8691 / 1250000 : ℝ) * (w 2 * w 5) + (4183 / 625000 : ℝ) * (w 2 * w 6)) + ((1429 / 312500 : ℝ) * (w 2 * w 7) + ((7141 / 1250000 : ℝ) * (w 2 * w 8) + (3383 / 625000 : ℝ) * (w 2 * w 9)))) + (((6791 / 1250000 : ℝ) * (w 2 * w 10) + (827 / 156250 : ℝ) * (w 2 * w 11)) + ((7741 / 1250000 : ℝ) * (w 2 * w 12) + ((451 / 156250 : ℝ) * (w 3 * w 3) + (1979 / 312500 : ℝ) * (w 3 * w 4))))) + ((((8391 / 1250000 : ℝ) * (w 3 * w 5) + (4033 / 625000 : ℝ) * (w 3 * w 6)) + ((3333 / 625000 : ℝ) * (w 3 * w 7) + ((5591 / 1250000 : ℝ) * (w 3 * w 8) + (1929 / 312500 : ℝ) * (w 3 * w 9)))) + (((6491 / 1250000 : ℝ) * (w 3 * w 10) + ((3783 / 625000 : ℝ) * (w 3 * w 11) + (7441 / 1250000 : ℝ) * (w 3 * w 12))) + ((1077 / 312500 : ℝ) * (w 4 * w 4) + ((7841 / 1250000 : ℝ) * (w 4 * w 5) + (1879 / 312500 : ℝ) * (w 4 * w 6))))))) + ((((((3683 / 625000 : ℝ) * (w 4 * w 7) + (5041 / 1250000 : ℝ) * (w 4 * w 8)) + ((526 / 78125 : ℝ) * (w 4 * w 9) + ((8441 / 1250000 : ℝ) * (w 4 * w 10) + (2883 / 625000 : ℝ) * (w 4 * w 11)))) + (((8141 / 1250000 : ℝ) * (w 4 * w 12) + (3533 / 1250000 : ℝ) * (w 5 * w 5)) + ((5491 / 1250000 : ℝ) * (w 5 * w 6) + ((9091 / 1250000 : ℝ) * (w 5 * w 7) + (1379 / 312500 : ℝ) * (w 5 * w 8))))) + ((((8891 / 1250000 : ℝ) * (w 5 * w 9) + (3833 / 625000 : ℝ) * (w 5 * w 10)) + ((6241 / 1250000 : ℝ) * (w 5 * w 11) + ((1529 / 312500 : ℝ) * (w 5 * w 12) + (979 / 625000 : ℝ) * (w 6 * w 6)))) + (((4383 / 625000 : ℝ) * (w 6 * w 7) + ((6441 / 1250000 : ℝ) * (w 6 * w 8) + (4283 / 625000 : ℝ) * (w 6 * w 9))) + ((7341 / 1250000 : ℝ) * (w 6 * w 10) + ((3583 / 625000 : ℝ) * (w 6 * w 11) + (7041 / 1250000 : ℝ) * (w 6 * w 12)))))) + (((((1529 / 625000 : ℝ) * (w 7 * w 7) + (6291 / 1250000 : ℝ) * (w 7 * w 8)) + ((1479 / 312500 : ℝ) * (w 7 * w 9) + ((8441 / 1250000 : ℝ) * (w 7 * w 10) + (877 / 156250 : ℝ) * (w 7 * w 11)))) + (((9391 / 1250000 : ℝ) * (w 7 * w 12) + (4483 / 1250000 : ℝ) * (w 8 * w 8)) + ((8591 / 1250000 : ℝ) * (w 8 * w 9) + ((1529 / 312500 : ℝ) * (w 8 * w 10) + (9691 / 1250000 : ℝ) * (w 8 * w 11))))) + ((((727 / 156250 : ℝ) * (w 8 * w 12) + (1429 / 625000 : ℝ) * (w 9 * w 9)) + ((8241 / 1250000 : ℝ) * (w 9 * w 10) + ((2783 / 625000 : ℝ) * (w 9 * w 11) + (10441 / 1250000 : ℝ) * (w 9 * w 12)))) + (((4133 / 1250000 : ℝ) * (w 10 * w 10) + ((6841 / 1250000 : ℝ) * (w 10 * w 11) + (1679 / 312500 : ℝ) * (w 10 * w 12))) + ((1979 / 625000 : ℝ) * (w 11 * w 11) + ((7791 / 1250000 : ℝ) * (w 11 * w 12) + (2583 / 1250000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take003_0, take003_1, take003_2] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take003_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take003_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take003_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  linarith only [average, bad0, bad1, bad2]
#print axioms cell003
end E128Session82f0
