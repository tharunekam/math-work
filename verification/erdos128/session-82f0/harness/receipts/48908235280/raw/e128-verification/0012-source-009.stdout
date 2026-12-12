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

def take004_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take004_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | _ => w 12

def take004_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take004_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take004_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell004 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h38 : 0 ≤ (-(cut4 w)))
    (_h39 : 0 ≤ cut5 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take004_0 w i ∧ take004_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take004_0 w) = mass w / 2 := by
    norm_num [mass, take004_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take004_1 w i ∧ take004_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take004_1 w) = mass w / 2 := by
    norm_num [mass, take004_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take004_2 w i ∧ take004_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take004_2 w) = mass w / 2 := by
    norm_num [mass, take004_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 5 : ℝ) * (f2 w) + (3 / 5 : ℝ) * (f5 w)) + ((1 / 5 : ℝ) * (f6 w) + ((1 / 5 : ℝ) * (f13 w) + (2 / 5 : ℝ) * (f14 w)))) + (((2 / 5 : ℝ) * (f18 w) + ((1 / 5 : ℝ) * (f19 w) + (1 / 5 : ℝ) * (f20 w))) + ((1 / 5 : ℝ) * ((-(cut2 w))) + ((1 / 5 : ℝ) * (cut5 w) + (1 / 125 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take004_3 w i ∧ take004_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take004_3 w) = mass w / 2 := by
    norm_num [mass, take004_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut4 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take004_4 w i ∧ take004_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take004_4 w) = mass w / 2 := by
    norm_num [mass, take004_4] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((1769 / 10000 : ℝ) * (energy (take004_0 w)) + (14 / 125 : ℝ) * (energy (take004_1 w))) + ((2487 / 10000 : ℝ) * (energy (take004_2 w)) + ((1917 / 10000 : ℝ) * (energy (take004_3 w)) + (2707 / 10000 : ℝ) * (energy (take004_4 w))))) := by
    calc
      0 ≤ ((((((((12239 / 10000 : ℝ) * ((w 2) * (f2 w)) + (6727 / 10000 : ℝ) * ((w 2) * (f6 w))) + ((2239 / 10000 : ℝ) * ((w 2) * (f18 w)) + ((621 / 10000 : ℝ) * ((w 4) * (f6 w)) + (218 / 625 : ℝ) * ((w 5) * (f14 w))))) + (((489 / 2500 : ℝ) * ((w 5) * (f18 w)) + (31 / 625 : ℝ) * ((w 5) * (cut0 w))) + ((4287 / 10000 : ℝ) * ((w 10) * (f13 w)) + ((1323 / 5000 : ℝ) * ((w 11) * (f19 w)) + (3733 / 10000 : ℝ) * ((f0 w) * (f2 w)))))) + ((((2141 / 10000 : ℝ) * ((f0 w) * (cut5 w)) + (637 / 10000 : ℝ) * ((f1 w) * (f14 w))) + ((5191 / 10000 : ℝ) * ((f1 w) * (f20 w)) + ((177 / 625 : ℝ) * ((f2 w) * (f5 w)) + (63 / 2500 : ℝ) * ((f2 w) * (f6 w))))) + (((2793 / 2500 : ℝ) * ((f2 w) * (f7 w)) + (489 / 2500 : ℝ) * ((f2 w) * (f8 w))) + ((761 / 2000 : ℝ) * ((f2 w) * (f10 w)) + ((1179 / 10000 : ℝ) * ((f2 w) * (f15 w)) + (2897 / 10000 : ℝ) * ((f2 w) * (f18 w))))))) + (((((6267 / 10000 : ℝ) * ((f2 w) * (cut0 w)) + (143 / 1000 : ℝ) * ((f2 w) * ((-(cut1 w))))) + ((867 / 10000 : ℝ) * ((f2 w) * ((-(cut4 w)))) + ((1599 / 10000 : ℝ) * ((f3 w) * (f6 w)) + (819 / 10000 : ℝ) * ((f3 w) * (f12 w))))) + (((557 / 5000 : ℝ) * ((f3 w) * (f20 w)) + (71 / 500 : ℝ) * ((f3 w) * (cut0 w))) + ((63 / 10000 : ℝ) * ((f3 w) * ((-(cut2 w)))) + ((2363 / 10000 : ℝ) * ((f4 w) * (f6 w)) + (2169 / 10000 : ℝ) * ((f4 w) * (f19 w)))))) + ((((1077 / 5000 : ℝ) * ((f5 w) * (f6 w)) + (9269 / 10000 : ℝ) * ((f5 w) * (f7 w))) + ((4639 / 10000 : ℝ) * ((f5 w) * (f13 w)) + ((861 / 1250 : ℝ) * ((f5 w) * (f19 w)) + (1263 / 10000 : ℝ) * ((f5 w) * (f20 w))))) + (((193 / 500 : ℝ) * ((f5 w) * (cut5 w)) + ((1063 / 10000 : ℝ) * ((f6 w) * (f10 w)) + (111 / 2000 : ℝ) * ((f6 w) * (f15 w)))) + ((419 / 10000 : ℝ) * ((f6 w) * (f20 w)) + ((6851 / 10000 : ℝ) * ((f6 w) * (cut0 w)) + (177 / 2500 : ℝ) * ((f6 w) * ((-(cut1 w)))))))))) + ((((((711 / 2000 : ℝ) * ((f6 w) * (cut5 w)) + (612 / 625 : ℝ) * ((f7 w) * (f7 w))) + ((2543 / 2000 : ℝ) * ((f7 w) * (f10 w)) + ((3333 / 10000 : ℝ) * ((f7 w) * (f13 w)) + (369 / 2500 : ℝ) * ((f7 w) * (f14 w))))) + (((17 / 20 : ℝ) * ((f7 w) * (f19 w)) + (923 / 5000 : ℝ) * ((f8 w) * (f13 w))) + ((911 / 2500 : ℝ) * ((f8 w) * (f19 w)) + ((2241 / 10000 : ℝ) * ((f8 w) * (f20 w)) + (923 / 5000 : ℝ) * ((f8 w) * ((-(cut2 w)))))))) + ((((923 / 5000 : ℝ) * ((f8 w) * (cut5 w)) + (17 / 200 : ℝ) * ((f9 w) * (f10 w))) + ((3747 / 10000 : ℝ) * ((f9 w) * (f13 w)) + ((5759 / 10000 : ℝ) * ((f9 w) * (f19 w)) + (17 / 1250 : ℝ) * ((f9 w) * (f20 w))))) + (((487 / 5000 : ℝ) * ((f9 w) * (cut5 w)) + ((341 / 400 : ℝ) * ((f10 w) * (f10 w)) + (7613 / 10000 : ℝ) * ((f10 w) * (f14 w)))) + ((3571 / 10000 : ℝ) * ((f10 w) * (f18 w)) + ((1263 / 1000 : ℝ) * ((f10 w) * (f19 w)) + (99 / 2500 : ℝ) * ((f10 w) * ((-(cut4 w))))))))) + (((((3251 / 10000 : ℝ) * ((f11 w) * (f19 w)) + (1553 / 10000 : ℝ) * ((f12 w) * (f13 w))) + ((453 / 2000 : ℝ) * ((f12 w) * (f19 w)) + ((59 / 2000 : ℝ) * ((f12 w) * (cut5 w)) + (343 / 5000 : ℝ) * ((f13 w) * (cut0 w))))) + (((929 / 5000 : ℝ) * ((f13 w) * ((-(cut3 w)))) + (3921 / 5000 : ℝ) * ((f14 w) * (f19 w))) + ((13 / 125 : ℝ) * ((f16 w) * (f20 w)) + ((1751 / 5000 : ℝ) * ((f18 w) * (f19 w)) + (1161 / 10000 : ℝ) * ((f18 w) * (cut5 w)))))) + ((((134 / 625 : ℝ) * ((f19 w) * (cut0 w)) + (41 / 2500 : ℝ) * ((f20 w) * ((-(cut1 w))))) + ((2043 / 10000 : ℝ) * ((cut0 w) * (cut5 w)) + ((1833 / 10000 : ℝ) * (((-(cut2 w))) * ((-(cut3 w)))) + (453 / 625000 : ℝ) * (w 0 * w 0)))) + (((3869 / 2500000 : ℝ) * (w 0 * w 1) + ((4429 / 2500000 : ℝ) * (w 0 * w 2) + (2107 / 1250000 : ℝ) * (w 0 * w 3))) + ((4089 / 2500000 : ℝ) * (w 0 * w 4) + ((1917 / 1250000 : ℝ) * (w 0 * w 5) + (3889 / 2500000 : ℝ) * (w 0 * w 6)))))))) + (((((((4119 / 2500000 : ℝ) * (w 0 * w 7) + (473 / 312500 : ℝ) * (w 0 * w 8)) + ((4059 / 2500000 : ℝ) * (w 0 * w 9) + ((1957 / 1250000 : ℝ) * (w 0 * w 10) + (941 / 625000 : ℝ) * (w 0 * w 11)))) + (((991 / 625000 : ℝ) * (w 0 * w 12) + (2057 / 2500000 : ℝ) * (w 1 * w 1)) + ((553 / 312500 : ℝ) * (w 1 * w 2) + ((4209 / 2500000 : ℝ) * (w 1 * w 3) + (1021 / 625000 : ℝ) * (w 1 * w 4))))) + ((((3829 / 2500000 : ℝ) * (w 1 * w 5) + (971 / 625000 : ℝ) * (w 1 * w 6)) + ((483 / 312500 : ℝ) * (w 1 * w 7) + ((4029 / 2500000 : ℝ) * (w 1 * w 8) + (2027 / 1250000 : ℝ) * (w 1 * w 9)))) + (((3909 / 2500000 : ℝ) * (w 1 * w 10) + ((3759 / 2500000 : ℝ) * (w 1 * w 11) + (3709 / 2500000 : ℝ) * (w 1 * w 12))) + ((2117 / 2500000 : ℝ) * (w 2 * w 2) + ((4019 / 2500000 : ℝ) * (w 2 * w 3) + (911 / 625000 : ℝ) * (w 2 * w 4)))))) + (((((3639 / 2500000 : ℝ) * (w 2 * w 5) + (1847 / 1250000 : ℝ) * (w 2 * w 6)) + ((107 / 78125 : ℝ) * (w 2 * w 7) + ((4089 / 2500000 : ℝ) * (w 2 * w 8) + (483 / 312500 : ℝ) * (w 2 * w 9)))) + (((3719 / 2500000 : ℝ) * (w 2 * w 10) + (3819 / 2500000 : ℝ) * (w 2 * w 11)) + ((4019 / 2500000 : ℝ) * (w 2 * w 12) + ((951 / 1250000 : ℝ) * (w 3 * w 3) + (3679 / 2500000 : ℝ) * (w 3 * w 4))))) + ((((1837 / 1250000 : ℝ) * (w 3 * w 5) + (3979 / 2500000 : ℝ) * (w 3 * w 6)) + ((3459 / 2500000 : ℝ) * (w 3 * w 7) + ((1031 / 625000 : ℝ) * (w 3 * w 8) + (3899 / 2500000 : ℝ) * (w 3 * w 9)))) + (((1877 / 1250000 : ℝ) * (w 3 * w 10) + ((1927 / 1250000 : ℝ) * (w 3 * w 11) + (2027 / 1250000 : ℝ) * (w 3 * w 12))) + ((1777 / 2500000 : ℝ) * (w 4 * w 4) + ((3799 / 2500000 : ℝ) * (w 4 * w 5) + (901 / 625000 : ℝ) * (w 4 * w 6))))))) + ((((((112 / 78125 : ℝ) * (w 4 * w 7) + (3999 / 2500000 : ℝ) * (w 4 * w 8)) + ((1887 / 1250000 : ℝ) * (w 4 * w 9) + ((3879 / 2500000 : ℝ) * (w 4 * w 10) + (3979 / 2500000 : ℝ) * (w 4 * w 11)))) + (((4179 / 2500000 : ℝ) * (w 4 * w 12) + (1011 / 1250000 : ℝ) * (w 5 * w 5)) + ((3849 / 2500000 : ℝ) * (w 5 * w 6) + ((3829 / 2500000 : ℝ) * (w 5 * w 7) + (117 / 78125 : ℝ) * (w 5 * w 8))))) + ((((4019 / 2500000 : ℝ) * (w 5 * w 9) + (1031 / 625000 : ℝ) * (w 5 * w 10)) + ((1987 / 1250000 : ℝ) * (w 5 * w 11) + ((981 / 625000 : ℝ) * (w 5 * w 12) + (1827 / 2500000 : ℝ) * (w 6 * w 6)))) + (((971 / 625000 : ℝ) * (w 6 * w 7) + ((3799 / 2500000 : ℝ) * (w 6 * w 8) + (1081 / 625000 : ℝ) * (w 6 * w 9))) + ((3679 / 2500000 : ℝ) * (w 6 * w 10) + ((4279 / 2500000 : ℝ) * (w 6 * w 11) + (3729 / 2500000 : ℝ) * (w 6 * w 12)))))) + (((((1807 / 2500000 : ℝ) * (w 7 * w 7) + (4279 / 2500000 : ℝ) * (w 7 * w 8)) + ((1777 / 1250000 : ℝ) * (w 7 * w 9) + ((3909 / 2500000 : ℝ) * (w 7 * w 10) + (4009 / 2500000 : ℝ) * (w 7 * w 11)))) + (((4709 / 2500000 : ℝ) * (w 7 * w 12) + (861 / 1250000 : ℝ) * (w 8 * w 8)) + ((3969 / 2500000 : ℝ) * (w 8 * w 9) + ((239 / 156250 : ℝ) * (w 8 * w 10) + (981 / 625000 : ℝ) * (w 8 * w 11))))) + ((((453 / 312500 : ℝ) * (w 8 * w 12) + (1997 / 2500000 : ℝ) * (w 9 * w 9)) + ((3849 / 2500000 : ℝ) * (w 9 * w 10) + ((3949 / 2500000 : ℝ) * (w 9 * w 11) + (3899 / 2500000 : ℝ) * (w 9 * w 12)))) + (((1051 / 1250000 : ℝ) * (w 10 * w 10) + ((951 / 625000 : ℝ) * (w 10 * w 11) + (1877 / 1250000 : ℝ) * (w 10 * w 12))) + ((61 / 78125 : ℝ) * (w 11 * w 11) + ((513 / 312500 : ℝ) * (w 11 * w 12) + (413 / 625000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take004_0, take004_1, take004_2, take004_3, take004_4] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take004_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take004_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take004_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take004_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take004_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4]
#print axioms cell004
end E128Session82f0
