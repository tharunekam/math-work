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

def take092_0 (w : W) : W := fun i => match i.val with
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

def take092_1 (w : W) : W := fun i => match i.val with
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

def take092_2 (w : W) : W := fun i => match i.val with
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

def take092_3 (w : W) : W := fun i => match i.val with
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

def take092_4 (w : W) : W := fun i => match i.val with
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

def take092_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take092_6 (w : W) : W := fun i => match i.val with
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

theorem cell092 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (h43 : 0 ≤ (-(cut93 w)))
    (h44 : 0 ≤ cut94 w)
    (h45 : 0 ≤ (-(cut95 w)))
    (h46 : 0 ≤ cut96 w) : Good w := by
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
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (cut96 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap0 : ∀ i, 0 ≤ take092_0 w i ∧ take092_0 w i ≤ w i := by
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
  have mass0 : mass (take092_0 w) = mass w / 2 := by
    norm_num [mass, take092_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap1 : ∀ i, 0 ≤ take092_1 w i ∧ take092_1 w i ≤ w i := by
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
  have mass1 : mass (take092_1 w) = mass w / 2 := by
    norm_num [mass, take092_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap2 : ∀ i, 0 ≤ take092_2 w i ∧ take092_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take092_2 w) = mass w / 2 := by
    norm_num [mass, take092_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap3 : ∀ i, 0 ≤ take092_3 w i ∧ take092_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take092_3 w) = mass w / 2 := by
    norm_num [mass, take092_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (cut96 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap4 : ∀ i, 0 ≤ take092_4 w i ∧ take092_4 w i ≤ w i := by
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
  have mass4 : mass (take092_4 w) = mass w / 2 := by
    norm_num [mass, take092_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ (cut96 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi5 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f1 w + (f6 w + f7 w)) + (f8 w + ((-(cut85 w)) + cut96 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap5 : ∀ i, 0 ≤ take092_5 w i ∧ take092_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take092_5 w) = mass w / 2 := by
    norm_num [mass, take092_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f1 w + f5 w) + (f7 w + (f8 w + 2 * (cut96 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96] ; ring
  have cap6 : ∀ i, 0 ≤ take092_6 w i ∧ take092_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take092_6 w) = mass w / 2 := by
    norm_num [mass, take092_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((341 / 5000 : ℝ) * (energy (take092_0 w)) + ((979 / 5000 : ℝ) * (energy (take092_1 w)) + (123 / 1000 : ℝ) * (energy (take092_2 w)))) + (((599 / 10000 : ℝ) * (energy (take092_3 w)) + (617 / 2500 : ℝ) * (energy (take092_4 w))) + ((7 / 1250 : ℝ) * (energy (take092_5 w)) + (3007 / 10000 : ℝ) * (energy (take092_6 w))))) := by
    calc
      0 ≤ ((((((((337 / 10000 : ℝ) * ((w 0) * (f7 w)) + (451 / 2500 : ℝ) * ((w 0) * (f9 w))) + ((39 / 2500 : ℝ) * ((w 0) * (f19 w)) + ((299 / 10000 : ℝ) * ((w 2) * (f1 w)) + (299 / 10000 : ℝ) * ((w 2) * (f7 w))))) + (((273 / 2000 : ℝ) * ((w 2) * (f9 w)) + (409 / 1250 : ℝ) * ((w 5) * (f0 w))) + ((157 / 2000 : ℝ) * ((w 5) * (f1 w)) + ((2427 / 5000 : ℝ) * ((w 5) * (f2 w)) + (277 / 2000 : ℝ) * ((w 5) * (f3 w)))))) + ((((2329 / 10000 : ℝ) * ((w 5) * (f5 w)) + (163 / 625 : ℝ) * ((w 5) * (f7 w))) + ((159 / 1250 : ℝ) * ((w 5) * (f9 w)) + ((2637 / 10000 : ℝ) * ((w 5) * (f19 w)) + (113 / 10000 : ℝ) * ((w 5) * ((-(cut76 w))))))) + (((52 / 625 : ℝ) * ((w 5) * ((-(cut93 w)))) + ((1871 / 10000 : ℝ) * ((w 12) * (cut94 w)) + (299 / 10000 : ℝ) * ((f0 w) * (f10 w)))) + ((3441 / 10000 : ℝ) * ((f1 w) * (f7 w)) + ((693 / 5000 : ℝ) * ((f1 w) * (f8 w)) + (459 / 10000 : ℝ) * ((f1 w) * (f10 w))))))) + (((((517 / 10000 : ℝ) * ((f1 w) * (f19 w)) + (43 / 400 : ℝ) * ((f1 w) * (cut92 w))) + ((1683 / 2500 : ℝ) * ((f1 w) * (cut96 w)) + ((2817 / 10000 : ℝ) * ((f2 w) * (f6 w)) + (351 / 1250 : ℝ) * ((f2 w) * (f8 w))))) + (((671 / 10000 : ℝ) * ((f2 w) * (f10 w)) + (689 / 10000 : ℝ) * ((f2 w) * (f13 w))) + ((1691 / 10000 : ℝ) * ((f2 w) * (f18 w)) + ((1877 / 10000 : ℝ) * ((f2 w) * (f19 w)) + (299 / 10000 : ℝ) * ((f2 w) * (cut88 w)))))) + ((((73 / 2500 : ℝ) * ((f2 w) * ((-(cut93 w)))) + (2613 / 10000 : ℝ) * ((f2 w) * (cut96 w))) + ((419 / 10000 : ℝ) * ((f3 w) * (f13 w)) + ((103 / 2500 : ℝ) * ((f3 w) * (cut96 w)) + (299 / 10000 : ℝ) * ((f4 w) * (cut94 w))))) + (((299 / 10000 : ℝ) * ((f4 w) * (cut96 w)) + ((3 / 100 : ℝ) * ((f5 w) * (f6 w)) + (277 / 2000 : ℝ) * ((f5 w) * (f8 w)))) + ((547 / 2500 : ℝ) * ((f5 w) * (f10 w)) + ((579 / 2500 : ℝ) * ((f5 w) * (f13 w)) + (203 / 1250 : ℝ) * ((f5 w) * (f15 w)))))))) + ((((((81 / 2500 : ℝ) * ((f5 w) * ((-(cut91 w)))) + (183 / 10000 : ℝ) * ((f5 w) * (cut92 w))) + ((2839 / 5000 : ℝ) * ((f5 w) * (cut96 w)) + ((52 / 625 : ℝ) * ((f6 w) * ((-(cut93 w)))) + (213 / 2500 : ℝ) * ((f7 w) * (f19 w))))) + (((691 / 10000 : ℝ) * ((f7 w) * (cut94 w)) + (579 / 10000 : ℝ) * ((f7 w) * (cut96 w))) + ((169 / 5000 : ℝ) * ((f8 w) * (f8 w)) + ((273 / 2000 : ℝ) * ((f8 w) * (cut88 w)) + (1009 / 5000 : ℝ) * ((f8 w) * ((-(cut89 w)))))))) + ((((851 / 5000 : ℝ) * ((f8 w) * ((-(cut93 w)))) + (3583 / 10000 : ℝ) * ((f8 w) * (cut96 w))) + ((3 / 50 : ℝ) * ((f9 w) * ((-(cut89 w)))) + ((701 / 5000 : ℝ) * ((f10 w) * (f10 w)) + (117 / 10000 : ℝ) * ((f10 w) * (f19 w))))) + (((283 / 2500 : ℝ) * ((f10 w) * ((-(cut89 w)))) + ((1767 / 10000 : ℝ) * ((f10 w) * (cut94 w)) + (531 / 1000 : ℝ) * ((f10 w) * ((-(cut95 w)))))) + ((1327 / 10000 : ℝ) * ((f10 w) * (cut96 w)) + ((2413 / 10000 : ℝ) * ((f13 w) * (f13 w)) + (1681 / 10000 : ℝ) * ((f15 w) * ((-(cut93 w))))))))) + (((((283 / 2500 : ℝ) * ((f18 w) * (f19 w)) + (57 / 500 : ℝ) * ((f19 w) * (f19 w))) + ((19 / 2000 : ℝ) * ((f19 w) * (cut92 w)) + ((2237 / 10000 : ℝ) * (((-(cut0 w))) * (cut96 w)) + (3 / 100 : ℝ) * (((-(cut76 w))) * ((-(cut93 w))))))) + (((1393 / 10000 : ℝ) * ((cut84 w) * (cut84 w)) + (267 / 5000 : ℝ) * ((cut84 w) * ((-(cut95 w))))) + ((1767 / 10000 : ℝ) * ((cut84 w) * (cut96 w)) + ((3 / 50 : ℝ) * (((-(cut85 w))) * (cut94 w)) + (69 / 625 : ℝ) * (((-(cut85 w))) * ((-(cut95 w)))))))) + ((((159 / 5000 : ℝ) * (((-(cut85 w))) * (cut96 w)) + (52 / 625 : ℝ) * (((-(cut89 w))) * ((-(cut89 w))))) + ((809 / 5000 : ℝ) * (((-(cut93 w))) * (cut96 w)) + ((709 / 10000 : ℝ) * (((-(cut95 w))) * ((-(cut95 w)))) + (559 / 640000 : ℝ) * (w 0 * w 0)))) + (((547 / 320000 : ℝ) * (w 0 * w 1) + ((64363 / 320000 : ℝ) * (w 0 * w 2) + (111 / 64000 : ℝ) * (w 0 * w 3))) + ((567 / 320000 : ℝ) * (w 0 * w 4) + ((111 / 64000 : ℝ) * (w 0 * w 5) + (107 / 64000 : ℝ) * (w 0 * w 6)))))))) + (((((((579 / 320000 : ℝ) * (w 0 * w 7) + (571 / 320000 : ℝ) * (w 0 * w 8)) + ((527 / 320000 : ℝ) * (w 0 * w 9) + ((559 / 320000 : ℝ) * (w 0 * w 10) + (539 / 320000 : ℝ) * (w 0 * w 11)))) + (((583 / 320000 : ℝ) * (w 0 * w 12) + (107 / 128000 : ℝ) * (w 1 * w 1)) + ((23 / 12800 : ℝ) * (w 1 * w 2) + ((23 / 12800 : ℝ) * (w 1 * w 3) + (587 / 320000 : ℝ) * (w 1 * w 4))))) + ((((23 / 12800 : ℝ) * (w 1 * w 5) + (111 / 64000 : ℝ) * (w 1 * w 6)) + ((599 / 320000 : ℝ) * (w 1 * w 7) + ((559 / 320000 : ℝ) * (w 1 * w 8) + (103 / 64000 : ℝ) * (w 1 * w 9)))) + (((579 / 320000 : ℝ) * (w 1 * w 10) + ((527 / 320000 : ℝ) * (w 1 * w 11) + (603 / 320000 : ℝ) * (w 1 * w 12))) + ((551 / 640000 : ℝ) * (w 2 * w 2) + ((551 / 320000 : ℝ) * (w 2 * w 3) + (531 / 320000 : ℝ) * (w 2 * w 4)))))) + (((((551 / 320000 : ℝ) * (w 2 * w 5) + (563 / 320000 : ℝ) * (w 2 * w 6)) + ((511 / 320000 : ℝ) * (w 2 * w 7) + ((567 / 320000 : ℝ) * (w 2 * w 8) + (587 / 320000 : ℝ) * (w 2 * w 9)))) + (((523 / 320000 : ℝ) * (w 2 * w 10) + (567 / 320000 : ℝ) * (w 2 * w 11)) + ((547 / 320000 : ℝ) * (w 2 * w 12) + ((551 / 640000 : ℝ) * (w 3 * w 3) + (531 / 320000 : ℝ) * (w 3 * w 4))))) + ((((551 / 320000 : ℝ) * (w 3 * w 5) + (563 / 320000 : ℝ) * (w 3 * w 6)) + ((511 / 320000 : ℝ) * (w 3 * w 7) + ((567 / 320000 : ℝ) * (w 3 * w 8) + (587 / 320000 : ℝ) * (w 3 * w 9)))) + (((523 / 320000 : ℝ) * (w 3 * w 10) + ((567 / 320000 : ℝ) * (w 3 * w 11) + (547 / 320000 : ℝ) * (w 3 * w 12))) + ((511 / 640000 : ℝ) * (w 4 * w 4) + ((531 / 320000 : ℝ) * (w 4 * w 5) + (543 / 320000 : ℝ) * (w 4 * w 6))))))) + ((((((491 / 320000 : ℝ) * (w 4 * w 7) + (579 / 320000 : ℝ) * (w 4 * w 8)) + ((567 / 320000 : ℝ) * (w 4 * w 9) + ((503 / 320000 : ℝ) * (w 4 * w 10) + (579 / 320000 : ℝ) * (w 4 * w 11)))) + (((527 / 320000 : ℝ) * (w 4 * w 12) + (487 / 640000 : ℝ) * (w 5 * w 5)) + ((499 / 320000 : ℝ) * (w 5 * w 6) + ((543 / 320000 : ℝ) * (w 5 * w 7) + (107 / 64000 : ℝ) * (w 5 * w 8))))) + ((((587 / 320000 : ℝ) * (w 5 * w 9) + (523 / 320000 : ℝ) * (w 5 * w 10)) + ((567 / 320000 : ℝ) * (w 5 * w 11) + ((547 / 320000 : ℝ) * (w 5 * w 12) + (511 / 640000 : ℝ) * (w 6 * w 6)))) + (((111 / 64000 : ℝ) * (w 6 * w 7) + ((103 / 64000 : ℝ) * (w 6 * w 8) + (567 / 320000 : ℝ) * (w 6 * w 9))) + ((107 / 64000 : ℝ) * (w 6 * w 10) + ((547 / 320000 : ℝ) * (w 6 * w 11) + (559 / 320000 : ℝ) * (w 6 * w 12)))))) + (((((471 / 640000 : ℝ) * (w 7 * w 7) + (591 / 320000 : ℝ) * (w 7 * w 8)) + ((547 / 320000 : ℝ) * (w 7 * w 9) + ((103 / 64000 : ℝ) * (w 7 * w 10) + (559 / 320000 : ℝ) * (w 7 * w 11)))) + (((571 / 320000 : ℝ) * (w 7 * w 12) + (519 / 640000 : ℝ) * (w 8 * w 8)) + ((571 / 320000 : ℝ) * (w 8 * w 9) + ((539 / 320000 : ℝ) * (w 8 * w 10) + (519 / 320000 : ℝ) * (w 8 * w 11))))) + ((((563 / 320000 : ℝ) * (w 8 * w 12) + (559 / 640000 : ℝ) * (w 9 * w 9)) + ((591 / 320000 : ℝ) * (w 9 * w 10) + ((539 / 320000 : ℝ) * (w 9 * w 11) + (551 / 320000 : ℝ) * (w 9 * w 12)))) + (((99 / 128000 : ℝ) * (w 10 * w 10) + ((603 / 320000 : ℝ) * (w 10 * w 11) + (519 / 320000 : ℝ) * (w 10 * w 12))) + ((519 / 640000 : ℝ) * (w 11 * w 11) + ((531 / 320000 : ℝ) * (w 11 * w 12) + (543 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h14)) (mul_nonneg (by norm_num) (mul_nonneg h2 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (mul_nonneg (by norm_num) (mul_nonneg h5 h13))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h16)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h18)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h44)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h46)) (mul_nonneg (by norm_num) (mul_nonneg h17 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h26)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h18 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h44)) (mul_nonneg (by norm_num) (mul_nonneg h20 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (mul_nonneg (by norm_num) (mul_nonneg h21 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h45)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (mul_nonneg (by norm_num) (mul_nonneg h28 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h46)) (mul_nonneg (by norm_num) (mul_nonneg h36 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h44)) (mul_nonneg (by norm_num) (mul_nonneg h38 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h46)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h45 h45)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, cut94, cut95, cut96, take092_0, take092_1, take092_2, take092_3, take092_4, take092_5, take092_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take092_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take092_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take092_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take092_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take092_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take092_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take092_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell092
end E128Session82f0.QFull
