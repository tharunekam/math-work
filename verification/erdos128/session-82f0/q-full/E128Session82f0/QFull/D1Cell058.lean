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

def take058_0 (w : W) : W := fun i => match i.val with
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

def take058_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take058_2 (w : W) : W := fun i => match i.val with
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

def take058_3 (w : W) : W := fun i => match i.val with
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

def take058_4 (w : W) : W := fun i => match i.val with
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

def take058_5 (w : W) : W := fun i => match i.val with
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

theorem cell058 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ (-(cut50 w)))
    (h41 : 0 ≤ cut59 w)
    (h42 : 0 ≤ (-(cut60 w)))
    (h43 : 0 ≤ (-(cut61 w))) : Good w := by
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
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f7 w)) + ((1 / 2 : ℝ) * (f8 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap0 : ∀ i, 0 ≤ take058_0 w i ∧ take058_0 w i ≤ w i := by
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
  have mass0 : mass (take058_0 w) = mass w / 2 := by
    norm_num [mass, take058_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap1 : ∀ i, 0 ≤ take058_1 w i ∧ take058_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take058_1 w) = mass w / 2 := by
    norm_num [mass, take058_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f12 w) + (1 / 2 : ℝ) * (f13 w))) + ((1 / 2 : ℝ) * (f15 w) + (cut45 w + (1 / 2 : ℝ) * (cut46 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi2 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap2 : ∀ i, 0 ≤ take058_2 w i ∧ take058_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take058_2 w) = mass w / 2 := by
    norm_num [mass, take058_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap3 : ∀ i, 0 ≤ take058_3 w i ∧ take058_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take058_3 w) = mass w / 2 := by
    norm_num [mass, take058_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f3 w) + (1 / 3 : ℝ) * (f5 w)) + ((1 / 3 : ℝ) * (f7 w) + (1 / 3 : ℝ) * (f9 w))) + (((1 / 3 : ℝ) * ((-(cut0 w))) + (1 / 3 : ℝ) * (cut45 w)) + ((2 / 3 : ℝ) * (cut46 w) + (1 / 3 : ℝ) * (w 11)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap4 : ∀ i, 0 ≤ take058_4 w i ∧ take058_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take058_4 w) = mass w / 2 := by
    norm_num [mass, take058_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + ((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (f17 w))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut0 w)))) + ((1 / 2 : ℝ) * ((-(cut48 w))) + (1 / 2 : ℝ) * ((-(cut61 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap5 : ∀ i, 0 ≤ take058_5 w i ∧ take058_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take058_5 w) = mass w / 2 := by
    norm_num [mass, take058_5] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((33 / 200 : ℝ) * (energy (take058_0 w)) + ((23 / 500 : ℝ) * (energy (take058_1 w)) + (1 / 8 : ℝ) * (energy (take058_2 w)))) + ((149 / 1000 : ℝ) * (energy (take058_3 w)) + ((12 / 125 : ℝ) * (energy (take058_4 w)) + (419 / 1000 : ℝ) * (energy (take058_5 w))))) := by
    calc
      0 ≤ ((((((((69 / 1000 : ℝ) * ((w 1) * (cut46 w)) + (33 / 1000 : ℝ) * ((w 2) * (f18 w))) + ((29 / 200 : ℝ) * ((w 2) * (f19 w)) + ((31 / 1000 : ℝ) * ((w 5) * (f9 w)) + (7 / 500 : ℝ) * ((w 5) * (f18 w))))) + (((87 / 500 : ℝ) * ((w 5) * ((-(cut61 w)))) + (43 / 1000 : ℝ) * ((w 9) * (cut46 w))) + ((97 / 1000 : ℝ) * ((f0 w) * (cut46 w)) + ((33 / 500 : ℝ) * ((f1 w) * (cut59 w)) + (51 / 250 : ℝ) * ((f2 w) * (f2 w)))))) + ((((269 / 1000 : ℝ) * ((f2 w) * (f3 w)) + (36 / 125 : ℝ) * ((f2 w) * (f6 w))) + ((91 / 1000 : ℝ) * ((f2 w) * (f13 w)) + ((6 / 125 : ℝ) * ((f2 w) * (cut45 w)) + (1 / 500 : ℝ) * ((f2 w) * (cut49 w))))) + (((9 / 250 : ℝ) * ((f3 w) * (f16 w)) + ((14 / 25 : ℝ) * ((f3 w) * (f19 w)) + (193 / 500 : ℝ) * ((f3 w) * ((-(cut61 w)))))) + ((83 / 1000 : ℝ) * ((f4 w) * (f19 w)) + ((57 / 500 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (89 / 500 : ℝ) * ((f4 w) * (cut59 w))))))) + (((((69 / 200 : ℝ) * ((f4 w) * ((-(cut61 w)))) + (23 / 200 : ℝ) * ((f5 w) * (f20 w))) + ((17 / 200 : ℝ) * ((f5 w) * (cut46 w)) + ((117 / 500 : ℝ) * ((f5 w) * (cut59 w)) + (23 / 200 : ℝ) * ((f6 w) * (f8 w))))) + (((249 / 1000 : ℝ) * ((f6 w) * (f9 w)) + ((7 / 100 : ℝ) * ((f6 w) * (f16 w)) + (17 / 1000 : ℝ) * ((f6 w) * (f17 w)))) + ((117 / 1000 : ℝ) * ((f6 w) * (f19 w)) + ((1 / 1000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (59 / 1000 : ℝ) * ((f6 w) * ((-(cut48 w)))))))) + ((((313 / 1000 : ℝ) * ((f7 w) * (f13 w)) + (313 / 1000 : ℝ) * ((f7 w) * (cut45 w))) + ((23 / 100 : ℝ) * ((f7 w) * (cut46 w)) + ((117 / 500 : ℝ) * ((f7 w) * (cut59 w)) + (23 / 100 : ℝ) * ((f8 w) * (f16 w))))) + (((113 / 250 : ℝ) * ((f8 w) * (cut45 w)) + ((113 / 500 : ℝ) * ((f8 w) * (cut46 w)) + (21 / 500 : ℝ) * ((f8 w) * ((-(cut48 w)))))) + ((221 / 1000 : ℝ) * ((f8 w) * ((-(cut61 w)))) + ((33 / 500 : ℝ) * ((f9 w) * (f15 w)) + (323 / 1000 : ℝ) * ((f9 w) * (f20 w)))))))) + ((((((257 / 1000 : ℝ) * ((f9 w) * (cut45 w)) + (9 / 200 : ℝ) * ((f9 w) * (cut46 w))) + ((87 / 1000 : ℝ) * ((f9 w) * ((-(cut50 w)))) + ((33 / 125 : ℝ) * ((f10 w) * (cut46 w)) + (539 / 1000 : ℝ) * ((f10 w) * ((-(cut61 w))))))) + (((61 / 250 : ℝ) * ((f12 w) * (cut46 w)) + ((89 / 1000 : ℝ) * ((f12 w) * ((-(cut61 w)))) + (63 / 1000 : ℝ) * ((f13 w) * (f17 w)))) + ((23 / 200 : ℝ) * ((f13 w) * (f20 w)) + ((21 / 500 : ℝ) * ((f13 w) * ((-(cut50 w)))) + (1 / 20 : ℝ) * ((f14 w) * (cut59 w)))))) + ((((19 / 125 : ℝ) * ((f15 w) * (f18 w)) + (7 / 50 : ℝ) * ((f15 w) * ((-(cut61 w))))) + ((139 / 1000 : ℝ) * ((f16 w) * (f16 w)) + ((19 / 250 : ℝ) * ((f16 w) * (cut45 w)) + (113 / 1000 : ℝ) * ((f16 w) * (cut46 w))))) + (((81 / 1000 : ℝ) * ((f16 w) * ((-(cut48 w)))) + ((3 / 1000 : ℝ) * ((f16 w) * ((-(cut61 w)))) + (79 / 1000 : ℝ) * ((f17 w) * (cut59 w)))) + ((7 / 250 : ℝ) * ((f18 w) * ((-(cut48 w)))) + ((21 / 125 : ℝ) * ((f18 w) * ((-(cut50 w)))) + (29 / 500 : ℝ) * ((f18 w) * ((-(cut60 w))))))))) + (((((319 / 1000 : ℝ) * ((f19 w) * (cut46 w)) + (17 / 200 : ℝ) * ((f19 w) * ((-(cut48 w))))) + ((67 / 250 : ℝ) * ((f19 w) * ((-(cut50 w)))) + ((6 / 25 : ℝ) * ((f19 w) * (cut59 w)) + (47 / 1000 : ℝ) * ((f19 w) * ((-(cut61 w))))))) + (((63 / 500 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((21 / 500 : ℝ) * ((f20 w) * ((-(cut48 w)))) + (47 / 50 : ℝ) * (((-(cut0 w))) * (cut45 w)))) + ((287 / 1000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + ((53 / 1000 : ℝ) * (((-(cut0 w))) * (cut59 w)) + (103 / 1000 : ℝ) * ((cut45 w) * (cut45 w)))))) + ((((103 / 1000 : ℝ) * ((cut45 w) * (cut49 w)) + (19 / 500 : ℝ) * ((cut45 w) * (cut59 w))) + ((3 / 500 : ℝ) * ((cut45 w) * ((-(cut61 w)))) + ((27 / 500 : ℝ) * (((-(cut48 w))) * ((-(cut50 w)))) + (33 / 200 : ℝ) * (((-(cut48 w))) * (cut59 w))))) + (((233 / 1000 : ℝ) * (((-(cut50 w))) * ((-(cut50 w)))) + ((203 / 1000 : ℝ) * (((-(cut50 w))) * ((-(cut61 w)))) + (109 / 32000 : ℝ) * (w 0 * w 0))) + ((117 / 16000 : ℝ) * (w 0 * w 1) + ((127 / 16000 : ℝ) * (w 0 * w 2) + (143 / 16000 : ℝ) * (w 0 * w 3)))))))) + (((((((29 / 3200 : ℝ) * (w 0 * w 4) + (1 / 128 : ℝ) * (w 0 * w 5)) + ((111 / 16000 : ℝ) * (w 0 * w 6) + ((117 / 16000 : ℝ) * (w 0 * w 7) + (109 / 16000 : ℝ) * (w 0 * w 8)))) + (((113 / 16000 : ℝ) * (w 0 * w 9) + (123 / 16000 : ℝ) * (w 0 * w 10)) + ((107 / 16000 : ℝ) * (w 0 * w 11) + ((123 / 16000 : ℝ) * (w 0 * w 12) + (1 / 256 : ℝ) * (w 1 * w 1))))) + ((((27 / 3200 : ℝ) * (w 1 * w 2) + (151 / 16000 : ℝ) * (w 1 * w 3)) + ((137 / 16000 : ℝ) * (w 1 * w 4) + ((117 / 16000 : ℝ) * (w 1 * w 5) + (119 / 16000 : ℝ) * (w 1 * w 6)))) + (((109 / 16000 : ℝ) * (w 1 * w 7) + ((117 / 16000 : ℝ) * (w 1 * w 8) + (21 / 3200 : ℝ) * (w 1 * w 9))) + ((23 / 3200 : ℝ) * (w 1 * w 10) + ((23 / 3200 : ℝ) * (w 1 * w 11) + (23 / 3200 : ℝ) * (w 1 * w 12)))))) + (((((29 / 6400 : ℝ) * (w 2 * w 2) + (29 / 3200 : ℝ) * (w 2 * w 3)) + ((131 / 16000 : ℝ) * (w 2 * w 4) + ((19 / 3200 : ℝ) * (w 2 * w 5) + (97 / 16000 : ℝ) * (w 2 * w 6)))) + (((103 / 16000 : ℝ) * (w 2 * w 7) + ((111 / 16000 : ℝ) * (w 2 * w 8) + (23 / 3200 : ℝ) * (w 2 * w 9))) + ((1 / 128 : ℝ) * (w 2 * w 10) + ((109 / 16000 : ℝ) * (w 2 * w 11) + (141 / 16000 : ℝ) * (w 2 * w 12))))) + ((((113 / 32000 : ℝ) * (w 3 * w 3) + (99 / 16000 : ℝ) * (w 3 * w 4)) + ((19 / 3200 : ℝ) * (w 3 * w 5) + ((113 / 16000 : ℝ) * (w 3 * w 6) + (87 / 16000 : ℝ) * (w 3 * w 7)))) + (((127 / 16000 : ℝ) * (w 3 * w 8) + ((23 / 3200 : ℝ) * (w 3 * w 9) + (109 / 16000 : ℝ) * (w 3 * w 10))) + ((109 / 16000 : ℝ) * (w 3 * w 11) + ((157 / 16000 : ℝ) * (w 3 * w 12) + (17 / 6400 : ℝ) * (w 4 * w 4))))))) + ((((((97 / 16000 : ℝ) * (w 4 * w 5) + (23 / 3200 : ℝ) * (w 4 * w 6)) + ((89 / 16000 : ℝ) * (w 4 * w 7) + ((129 / 16000 : ℝ) * (w 4 * w 8) + (117 / 16000 : ℝ) * (w 4 * w 9)))) + (((19 / 3200 : ℝ) * (w 4 * w 10) + ((127 / 16000 : ℝ) * (w 4 * w 11) + (143 / 16000 : ℝ) * (w 4 * w 12))) + ((109 / 32000 : ℝ) * (w 5 * w 5) + ((127 / 16000 : ℝ) * (w 5 * w 6) + (117 / 16000 : ℝ) * (w 5 * w 7))))) + ((((1 / 128 : ℝ) * (w 5 * w 8) + (129 / 16000 : ℝ) * (w 5 * w 9)) + ((107 / 16000 : ℝ) * (w 5 * w 10) + ((123 / 16000 : ℝ) * (w 5 * w 11) + (123 / 16000 : ℝ) * (w 5 * w 12)))) + (((113 / 32000 : ℝ) * (w 6 * w 6) + ((27 / 3200 : ℝ) * (w 6 * w 7) + (111 / 16000 : ℝ) * (w 6 * w 8))) + ((131 / 16000 : ℝ) * (w 6 * w 9) + ((109 / 16000 : ℝ) * (w 6 * w 10) + (1 / 128 : ℝ) * (w 6 * w 11)))))) + (((((93 / 16000 : ℝ) * (w 6 * w 12) + (1 / 256 : ℝ) * (w 7 * w 7)) + ((133 / 16000 : ℝ) * (w 7 * w 8) + ((121 / 16000 : ℝ) * (w 7 * w 9) + (23 / 3200 : ℝ) * (w 7 * w 10)))) + (((131 / 16000 : ℝ) * (w 7 * w 11) + ((23 / 3200 : ℝ) * (w 7 * w 12) + (109 / 32000 : ℝ) * (w 8 * w 8))) + ((129 / 16000 : ℝ) * (w 8 * w 9) + ((107 / 16000 : ℝ) * (w 8 * w 10) + (107 / 16000 : ℝ) * (w 8 * w 11))))) + ((((107 / 16000 : ℝ) * (w 8 * w 12) + (117 / 32000 : ℝ) * (w 9 * w 9)) + ((127 / 16000 : ℝ) * (w 9 * w 10) + ((127 / 16000 : ℝ) * (w 9 * w 11) + (111 / 16000 : ℝ) * (w 9 * w 12)))) + (((21 / 6400 : ℝ) * (w 10 * w 10) + ((137 / 16000 : ℝ) * (w 10 * w 11) + (121 / 16000 : ℝ) * (w 10 * w 12))) + ((21 / 6400 : ℝ) * (w 11 * w 11) + ((121 / 16000 : ℝ) * (w 11 * w 12) + (21 / 6400 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h36)) (mul_nonneg (by norm_num) (mul_nonneg h2 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h22)) (mul_nonneg (by norm_num) (mul_nonneg h5 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (mul_nonneg (by norm_num) (mul_nonneg h9 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h43)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h41)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h28)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h43)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (mul_nonneg (by norm_num) (mul_nonneg h27 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (mul_nonneg (by norm_num) (mul_nonneg h29 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h43)) (mul_nonneg (by norm_num) (mul_nonneg h30 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (mul_nonneg (by norm_num) (mul_nonneg h31 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h41)) (mul_nonneg (by norm_num) (mul_nonneg h35 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (mul_nonneg (by norm_num) (mul_nonneg h35 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (mul_nonneg (by norm_num) (mul_nonneg h38 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h43)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61, take058_0, take058_1, take058_2, take058_3, take058_4, take058_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take058_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take058_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take058_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take058_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take058_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take058_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell058
end E128Session82f0.QFull
