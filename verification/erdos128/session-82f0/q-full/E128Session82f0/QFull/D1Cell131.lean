import E128Session82f0.QFull.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0.QFull

def take131_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take131_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take131_2 (w : W) : W := fun i => match i.val with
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

def take131_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take131_4 (w : W) : W := fun i => match i.val with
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

theorem cell131 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (_h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ (-(cut121 w)))
    (_h41 : 0 ≤ (-(cut127 w)))
    (_h42 : 0 ≤ (-(cut128 w)))
    (h43 : 0 ≤ (-(cut129 w)))
    (h44 : 0 ≤ (-(cut130 w)))
    (h45 : 0 ≤ cut131 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ (((f0 w + (1 / 2 : ℝ) * (f1 w)) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f8 w))) + ((f10 w + (1 / 2 : ℝ) * (f16 w)) + ((1 / 2 : ℝ) * ((-(cut0 w))) + ((1 / 2 : ℝ) * ((-(cut76 w))) + cut131 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have cap0 : ∀ i, 0 ≤ take131_0 w i ∧ take131_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take131_0 w) = mass w / 2 := by
    norm_num [mass, take131_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f12 w)) + ((-(cut84 w)) + (cut131 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (cut131 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have cap1 : ∀ i, 0 ≤ take131_1 w i ∧ take131_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take131_1 w) = mass w / 2 := by
    norm_num [mass, take131_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have cap2 : ∀ i, 0 ≤ take131_2 w i ∧ take131_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take131_2 w) = mass w / 2 := by
    norm_num [mass, take131_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut130 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ ((-(cut84 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have cap3 : ∀ i, 0 ≤ take131_3 w i ∧ take131_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take131_3 w) = mass w / 2 := by
    norm_num [mass, take131_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131] ; ring
  have cap4 : ∀ i, 0 ≤ take131_4 w i ∧ take131_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take131_4 w) = mass w / 2 := by
    norm_num [mass, take131_4] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((1 / 5 : ℝ) * (energy (take131_0 w)) + (327 / 1000 : ℝ) * (energy (take131_1 w))) + ((27 / 200 : ℝ) * (energy (take131_2 w)) + ((221 / 1000 : ℝ) * (energy (take131_3 w)) + (117 / 1000 : ℝ) * (energy (take131_4 w))))) := by
    calc
      0 ≤ ((((((((8 / 125 : ℝ) * ((w 0) * ((-(cut0 w)))) + (161 / 1000 : ℝ) * ((w 1) * ((-(cut84 w))))) + ((89 / 200 : ℝ) * ((w 3) * (f8 w)) + ((169 / 1000 : ℝ) * ((w 3) * (cut131 w)) + (9 / 1000 : ℝ) * ((w 4) * (f1 w))))) + (((8 / 125 : ℝ) * ((w 4) * (f9 w)) + (143 / 1000 : ℝ) * ((w 4) * ((-(cut84 w))))) + ((193 / 500 : ℝ) * ((w 7) * (cut131 w)) + ((39 / 500 : ℝ) * ((w 8) * (f2 w)) + (11 / 500 : ℝ) * ((w 8) * (cut131 w)))))) + ((((73 / 500 : ℝ) * ((w 10) * (f10 w)) + (1 / 50 : ℝ) * ((w 12) * ((-(cut84 w))))) + ((19 / 50 : ℝ) * ((f0 w) * (f2 w)) + ((201 / 1000 : ℝ) * ((f0 w) * (f9 w)) + (433 / 1000 : ℝ) * ((f0 w) * (f10 w))))) + (((393 / 500 : ℝ) * ((f0 w) * (f19 w)) + ((8 / 125 : ℝ) * ((f1 w) * (f1 w)) + (81 / 1000 : ℝ) * ((f1 w) * (f10 w)))) + ((39 / 500 : ℝ) * ((f1 w) * (f19 w)) + ((4 / 125 : ℝ) * ((f1 w) * (f20 w)) + (33 / 250 : ℝ) * ((f2 w) * (f2 w))))))) + (((((17 / 500 : ℝ) * ((f2 w) * (f3 w)) + (31 / 250 : ℝ) * ((f2 w) * (f4 w))) + ((127 / 500 : ℝ) * ((f2 w) * (f8 w)) + ((197 / 1000 : ℝ) * ((f2 w) * (f9 w)) + (83 / 1000 : ℝ) * ((f2 w) * (f11 w))))) + (((139 / 500 : ℝ) * ((f2 w) * ((-(cut45 w)))) + (11 / 200 : ℝ) * ((f2 w) * ((-(cut129 w))))) + ((91 / 200 : ℝ) * ((f2 w) * ((-(cut130 w)))) + ((61 / 1000 : ℝ) * ((f3 w) * (f9 w)) + (31 / 500 : ℝ) * ((f3 w) * (f20 w)))))) + ((((27 / 1000 : ℝ) * ((f3 w) * ((-(cut84 w)))) + (119 / 1000 : ℝ) * ((f4 w) * ((-(cut84 w))))) + ((137 / 1000 : ℝ) * ((f6 w) * (f8 w)) + ((97 / 500 : ℝ) * ((f6 w) * (f9 w)) + (49 / 500 : ℝ) * ((f6 w) * (f16 w))))) + (((63 / 1000 : ℝ) * ((f6 w) * (f19 w)) + ((49 / 500 : ℝ) * ((f6 w) * (f20 w)) + (137 / 1000 : ℝ) * ((f6 w) * ((-(cut0 w)))))) + ((11 / 200 : ℝ) * ((f7 w) * (f9 w)) + ((131 / 1000 : ℝ) * ((f8 w) * (f12 w)) + (8 / 125 : ℝ) * ((f8 w) * (f13 w)))))))) + ((((((8 / 125 : ℝ) * ((f8 w) * (f18 w)) + (81 / 200 : ℝ) * ((f8 w) * (f19 w))) + ((29 / 1000 : ℝ) * ((f8 w) * ((-(cut84 w)))) + ((439 / 500 : ℝ) * ((f9 w) * (f10 w)) + (93 / 200 : ℝ) * ((f9 w) * (f12 w))))) + (((201 / 1000 : ℝ) * ((f9 w) * (f13 w)) + (241 / 1000 : ℝ) * ((f9 w) * ((-(cut84 w))))) + ((461 / 500 : ℝ) * ((f9 w) * (cut131 w)) + ((319 / 1000 : ℝ) * ((f10 w) * (f10 w)) + (139 / 250 : ℝ) * ((f10 w) * (f12 w)))))) + ((((1 / 50 : ℝ) * ((f10 w) * (f14 w)) + (139 / 500 : ℝ) * ((f10 w) * (f16 w))) + ((37 / 250 : ℝ) * ((f10 w) * (f17 w)) + ((19 / 125 : ℝ) * ((f10 w) * (f18 w)) + (43 / 250 : ℝ) * ((f10 w) * (f20 w))))) + (((29 / 125 : ℝ) * ((f12 w) * (f12 w)) + ((149 / 500 : ℝ) * ((f12 w) * (f16 w)) + (137 / 1000 : ℝ) * ((f12 w) * (f18 w)))) + ((171 / 500 : ℝ) * ((f12 w) * ((-(cut45 w)))) + ((63 / 1000 : ℝ) * ((f12 w) * (cut131 w)) + (4 / 125 : ℝ) * ((f13 w) * (f20 w))))))) + (((((69 / 1000 : ℝ) * ((f13 w) * ((-(cut76 w)))) + (133 / 500 : ℝ) * ((f13 w) * (cut131 w))) + ((69 / 1000 : ℝ) * ((f14 w) * ((-(cut84 w)))) + ((29 / 1000 : ℝ) * ((f16 w) * ((-(cut76 w)))) + (69 / 1000 : ℝ) * ((f16 w) * ((-(cut84 w))))))) + (((8 / 125 : ℝ) * ((f18 w) * ((-(cut45 w)))) + ((1 / 1000 : ℝ) * ((f18 w) * ((-(cut121 w)))) + (23 / 200 : ℝ) * ((f18 w) * (cut131 w)))) + ((69 / 125 : ℝ) * ((f19 w) * ((-(cut0 w)))) + ((9 / 250 : ℝ) * ((f19 w) * ((-(cut84 w)))) + (587 / 1000 : ℝ) * ((f19 w) * ((-(cut130 w)))))))) + ((((519 / 1000 : ℝ) * ((f19 w) * (cut131 w)) + (29 / 1000 : ℝ) * ((f20 w) * ((-(cut76 w))))) + ((8 / 25 : ℝ) * ((f20 w) * (cut131 w)) + ((9 / 200 : ℝ) * (((-(cut0 w))) * ((-(cut84 w)))) + (13 / 1000 : ℝ) * (((-(cut45 w))) * ((-(cut84 w))))))) + (((127 / 500 : ℝ) * (((-(cut130 w))) * (cut131 w)) + ((41 / 12800 : ℝ) * (w 0 * w 0) + (201 / 32000 : ℝ) * (w 0 * w 1))) + ((241 / 32000 : ℝ) * (w 0 * w 2) + ((241 / 32000 : ℝ) * (w 0 * w 3) + (57 / 6400 : ℝ) * (w 0 * w 4)))))))) + (((((((321 / 32000 : ℝ) * (w 0 * w 5) + (313 / 32000 : ℝ) * (w 0 * w 6)) + ((317 / 32000 : ℝ) * (w 0 * w 7) + ((301 / 32000 : ℝ) * (w 0 * w 8) + (53 / 6400 : ℝ) * (w 0 * w 9)))) + (((261 / 32000 : ℝ) * (w 0 * w 10) + (281 / 32000 : ℝ) * (w 0 * w 11)) + ((197 / 32000 : ℝ) * (w 0 * w 12) + ((197 / 64000 : ℝ) * (w 1 * w 1) + (269 / 32000 : ℝ) * (w 1 * w 2))))) + ((((269 / 32000 : ℝ) * (w 1 * w 3) + (281 / 32000 : ℝ) * (w 1 * w 4)) + ((317 / 32000 : ℝ) * (w 1 * w 5) + ((309 / 32000 : ℝ) * (w 1 * w 6) + (313 / 32000 : ℝ) * (w 1 * w 7)))) + (((297 / 32000 : ℝ) * (w 1 * w 8) + ((261 / 32000 : ℝ) * (w 1 * w 9) + (257 / 32000 : ℝ) * (w 1 * w 10))) + ((277 / 32000 : ℝ) * (w 1 * w 11) + ((193 / 32000 : ℝ) * (w 1 * w 12) + (277 / 64000 : ℝ) * (w 2 * w 2)))))) + (((((277 / 32000 : ℝ) * (w 2 * w 3) + (257 / 32000 : ℝ) * (w 2 * w 4)) + ((261 / 32000 : ℝ) * (w 2 * w 5) + ((253 / 32000 : ℝ) * (w 2 * w 6) + (257 / 32000 : ℝ) * (w 2 * w 7)))) + (((241 / 32000 : ℝ) * (w 2 * w 8) + ((301 / 32000 : ℝ) * (w 2 * w 9) + (53 / 6400 : ℝ) * (w 2 * w 10))) + ((253 / 32000 : ℝ) * (w 2 * w 11) + ((53 / 6400 : ℝ) * (w 2 * w 12) + (277 / 64000 : ℝ) * (w 3 * w 3))))) + ((((257 / 32000 : ℝ) * (w 3 * w 4) + (261 / 32000 : ℝ) * (w 3 * w 5)) + ((253 / 32000 : ℝ) * (w 3 * w 6) + ((257 / 32000 : ℝ) * (w 3 * w 7) + (241 / 32000 : ℝ) * (w 3 * w 8)))) + (((301 / 32000 : ℝ) * (w 3 * w 9) + ((53 / 6400 : ℝ) * (w 3 * w 10) + (253 / 32000 : ℝ) * (w 3 * w 11))) + ((53 / 6400 : ℝ) * (w 3 * w 12) + ((301 / 64000 : ℝ) * (w 4 * w 4) + (241 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((53 / 6400 : ℝ) * (w 4 * w 6) + (269 / 32000 : ℝ) * (w 4 * w 7)) + ((253 / 32000 : ℝ) * (w 4 * w 8) + ((249 / 32000 : ℝ) * (w 4 * w 9) + (309 / 32000 : ℝ) * (w 4 * w 10)))) + (((233 / 32000 : ℝ) * (w 4 * w 11) + (309 / 32000 : ℝ) * (w 4 * w 12)) + ((49 / 12800 : ℝ) * (w 5 * w 5) + ((237 / 32000 : ℝ) * (w 5 * w 6) + (209 / 32000 : ℝ) * (w 5 * w 7))))) + ((((257 / 32000 : ℝ) * (w 5 * w 8) + (221 / 32000 : ℝ) * (w 5 * w 9)) + ((249 / 32000 : ℝ) * (w 5 * w 10) + ((237 / 32000 : ℝ) * (w 5 * w 11) + (69 / 6400 : ℝ) * (w 5 * w 12)))) + (((229 / 64000 : ℝ) * (w 6 * w 6) + ((233 / 32000 : ℝ) * (w 6 * w 7) + (249 / 32000 : ℝ) * (w 6 * w 8))) + ((49 / 6400 : ℝ) * (w 6 * w 9) + ((241 / 32000 : ℝ) * (w 6 * w 10) + (261 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((61 / 6400 : ℝ) * (w 6 * w 12) + (237 / 64000 : ℝ) * (w 7 * w 7)) + ((221 / 32000 : ℝ) * (w 7 * w 8) + ((281 / 32000 : ℝ) * (w 7 * w 9) + (277 / 32000 : ℝ) * (w 7 * w 10)))) + (((53 / 6400 : ℝ) * (w 7 * w 11) + ((277 / 32000 : ℝ) * (w 7 * w 12) + (269 / 64000 : ℝ) * (w 8 * w 8))) + ((233 / 32000 : ℝ) * (w 8 * w 9) + ((229 / 32000 : ℝ) * (w 8 * w 10) + (281 / 32000 : ℝ) * (w 8 * w 11))))) + ((((293 / 32000 : ℝ) * (w 8 * w 12) + (13 / 2560 : ℝ) * (w 9 * w 9)) + ((257 / 32000 : ℝ) * (w 9 * w 10) + ((49 / 6400 : ℝ) * (w 9 * w 11) + (9 / 1280 : ℝ) * (w 9 * w 12)))) + (((317 / 64000 : ℝ) * (w 10 * w 10) + ((241 / 32000 : ℝ) * (w 10 * w 11) + (317 / 32000 : ℝ) * (w 10 * w 12))) + ((293 / 64000 : ℝ) * (w 11 * w 11) + ((241 / 32000 : ℝ) * (w 11 * w 12) + (253 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (mul_nonneg (by norm_num) (mul_nonneg h1 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h45)) (mul_nonneg (by norm_num) (mul_nonneg h4 h14))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h12 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h22)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h14)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h24))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h22)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h22 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h26)) (mul_nonneg (by norm_num) (mul_nonneg h22 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h29)) (mul_nonneg (by norm_num) (mul_nonneg h25 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h45)) (mul_nonneg (by norm_num) (mul_nonneg h26 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (mul_nonneg (by norm_num) (mul_nonneg h26 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h29 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (mul_nonneg (by norm_num) (mul_nonneg h31 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h45)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h44 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, take131_0, take131_1, take131_2, take131_3, take131_4] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take131_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take131_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take131_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take131_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take131_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4]
#print axioms cell131
end E128Session82f0.QFull
