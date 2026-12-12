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

def take009_0 (w : W) : W := fun i => match i.val with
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

def take009_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell009 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut8 w)))
    (_h36 : 0 ≤ cut9 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut8 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take009_0 w i ∧ take009_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
  have mass0 : mass (take009_0 w) = mass w / 2 := by
    norm_num [mass, take009_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take009_1 w i ∧ take009_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take009_1 w) = mass w / 2 := by
    norm_num [mass, take009_1] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((429 / 1000 : ℝ) * (energy (take009_0 w)) + (571 / 1000 : ℝ) * (energy (take009_1 w))) := by
    calc
      0 ≤ ((((((((7 / 1000 : ℝ) * ((w 1) * (cut9 w)) + (207 / 1000 : ℝ) * ((w 2) * (f9 w))) + ((857 / 1000 : ℝ) * ((w 3) * (f8 w)) + (149 / 250 : ℝ) * ((w 4) * (f7 w)))) + (((847 / 1000 : ℝ) * ((w 6) * (f7 w)) + (33 / 500 : ℝ) * ((w 7) * (f6 w))) + ((1 / 20 : ℝ) * ((w 7) * (f19 w)) + ((33 / 250 : ℝ) * ((w 7) * (cut9 w)) + (143 / 500 : ℝ) * ((w 10) * (f9 w)))))) + ((((701 / 1000 : ℝ) * ((w 12) * (f2 w)) + (27 / 125 : ℝ) * ((w 12) * (f6 w))) + ((1 / 4 : ℝ) * ((f0 w) * (f19 w)) + (847 / 1000 : ℝ) * ((f1 w) * (f7 w)))) + (((1 / 4 : ℝ) * ((f1 w) * (f19 w)) + (7 / 1000 : ℝ) * ((f1 w) * (cut9 w))) + ((307 / 1000 : ℝ) * ((f2 w) * (f2 w)) + ((1299 / 1000 : ℝ) * ((f2 w) * (f3 w)) + (99 / 200 : ℝ) * ((f2 w) * (f5 w))))))) + (((((69 / 200 : ℝ) * ((f2 w) * (f7 w)) + (267 / 1000 : ℝ) * ((f2 w) * (f9 w))) + ((291 / 250 : ℝ) * ((f2 w) * (f10 w)) + (91 / 125 : ℝ) * ((f2 w) * (f11 w)))) + (((407 / 500 : ℝ) * ((f2 w) * (f19 w)) + (463 / 500 : ℝ) * ((f3 w) * (f6 w))) + ((843 / 1000 : ℝ) * ((f3 w) * (f7 w)) + ((857 / 1000 : ℝ) * ((f3 w) * (f10 w)) + (1499 / 1000 : ℝ) * ((f3 w) * (f19 w)))))) + ((((142 / 125 : ℝ) * ((f3 w) * (cut9 w)) + (1 / 4 : ℝ) * ((f4 w) * (f19 w))) + ((523 / 1000 : ℝ) * ((f5 w) * (f5 w)) + ((331 / 500 : ℝ) * ((f5 w) * (f6 w)) + (291 / 250 : ℝ) * ((f5 w) * (f7 w))))) + (((169 / 250 : ℝ) * ((f5 w) * (f10 w)) + (149 / 200 : ℝ) * ((f5 w) * (f19 w))) + ((589 / 1000 : ℝ) * ((f5 w) * (cut9 w)) + ((91 / 125 : ℝ) * ((f6 w) * (f9 w)) + (397 / 500 : ℝ) * ((f6 w) * (f10 w)))))))) + ((((((843 / 1000 : ℝ) * ((f6 w) * ((-(cut8 w)))) + (11 / 40 : ℝ) * ((f7 w) * (f7 w))) + ((847 / 1000 : ℝ) * ((f7 w) * (f8 w)) + (1197 / 1000 : ℝ) * ((f7 w) * (f9 w)))) + (((1387 / 1000 : ℝ) * ((f7 w) * (f10 w)) + (243 / 250 : ℝ) * ((f7 w) * (cut9 w))) + ((1 / 4 : ℝ) * ((f8 w) * (f19 w)) + ((67 / 250 : ℝ) * ((f9 w) * (f9 w)) + (601 / 1000 : ℝ) * ((f9 w) * (f10 w)))))) + ((((753 / 1000 : ℝ) * ((f9 w) * (f19 w)) + (13 / 20 : ℝ) * ((f9 w) * ((-(cut0 w))))) + ((61 / 125 : ℝ) * ((f9 w) * ((-(cut8 w)))) + ((1557 / 1000 : ℝ) * ((f9 w) * (cut9 w)) + (791 / 1000 : ℝ) * ((f10 w) * (f10 w))))) + (((657 / 500 : ℝ) * ((f10 w) * (f19 w)) + (1087 / 1000 : ℝ) * ((f10 w) * (cut9 w))) + ((389 / 500 : ℝ) * ((f11 w) * (f19 w)) + ((33 / 500 : ℝ) * ((f16 w) * (f16 w)) + (181 / 1000 : ℝ) * ((f16 w) * ((-(cut8 w))))))))) + (((((507 / 1000 : ℝ) * ((f19 w) * (f19 w)) + (167 / 500 : ℝ) * (((-(cut8 w))) * ((-(cut8 w))))) + ((271 / 200 : ℝ) * (((-(cut8 w))) * (cut9 w)) + (3667 / 2500000 : ℝ) * (w 0 * w 0))) + (((3667 / 1250000 : ℝ) * (w 0 * w 1) + (4267 / 1250000 : ℝ) * (w 0 * w 2)) + ((3017 / 1250000 : ℝ) * (w 0 * w 3) + ((2071 / 625000 : ℝ) * (w 0 * w 4) + (2071 / 625000 : ℝ) * (w 0 * w 5))))) + ((((2071 / 625000 : ℝ) * (w 0 * w 6) + (262 / 78125 : ℝ) * (w 0 * w 7)) + ((1721 / 625000 : ℝ) * (w 0 * w 8) + ((3667 / 1250000 : ℝ) * (w 0 * w 9) + (1671 / 625000 : ℝ) * (w 0 * w 10)))) + (((187 / 78125 : ℝ) * (w 0 * w 11) + (549 / 156250 : ℝ) * (w 0 * w 12)) + ((3667 / 2500000 : ℝ) * (w 1 * w 1) + ((4267 / 1250000 : ℝ) * (w 1 * w 2) + (4267 / 1250000 : ℝ) * (w 1 * w 3)))))))) + (((((((2071 / 625000 : ℝ) * (w 1 * w 4) + (2071 / 625000 : ℝ) * (w 1 * w 5)) + ((2071 / 625000 : ℝ) * (w 1 * w 6) + (262 / 78125 : ℝ) * (w 1 * w 7))) + (((1721 / 625000 : ℝ) * (w 1 * w 8) + (3667 / 1250000 : ℝ) * (w 1 * w 9)) + ((1671 / 625000 : ℝ) * (w 1 * w 10) + ((187 / 78125 : ℝ) * (w 1 * w 11) + (549 / 156250 : ℝ) * (w 1 * w 12))))) + ((((4867 / 2500000 : ℝ) * (w 2 * w 2) + (4867 / 1250000 : ℝ) * (w 2 * w 3)) + ((1121 / 625000 : ℝ) * (w 2 * w 4) + (873 / 312500 : ℝ) * (w 2 * w 5))) + (((873 / 312500 : ℝ) * (w 2 * w 6) + (573 / 312500 : ℝ) * (w 2 * w 7)) + ((349 / 156250 : ℝ) * (w 2 * w 8) + ((4267 / 1250000 : ℝ) * (w 2 * w 9) + (673 / 312500 : ℝ) * (w 2 * w 10)))))) + (((((1171 / 625000 : ℝ) * (w 2 * w 11) + (3121 / 625000 : ℝ) * (w 2 * w 12)) + ((4867 / 2500000 : ℝ) * (w 3 * w 3) + (1121 / 625000 : ℝ) * (w 3 * w 4))) + (((179871 / 625000 : ℝ) * (w 3 * w 5) + (873 / 312500 : ℝ) * (w 3 * w 6)) + ((573 / 312500 : ℝ) * (w 3 * w 7) + ((349 / 156250 : ℝ) * (w 3 * w 8) + (4267 / 1250000 : ℝ) * (w 3 * w 9))))) + ((((673 / 312500 : ℝ) * (w 3 * w 10) + (1171 / 625000 : ℝ) * (w 3 * w 11)) + ((3121 / 625000 : ℝ) * (w 3 * w 12) + ((2117 / 2500000 : ℝ) * (w 4 * w 4) + (3367 / 1250000 : ℝ) * (w 4 * w 5)))) + (((3367 / 1250000 : ℝ) * (w 4 * w 6) + (2167 / 1250000 : ℝ) * (w 4 * w 7)) + ((5167 / 1250000 : ℝ) * (w 4 * w 8) + ((723 / 312500 : ℝ) * (w 4 * w 9) + (2567 / 1250000 : ℝ) * (w 4 * w 10))))))) + ((((((4717 / 1250000 : ℝ) * (w 4 * w 11) + (3617 / 1250000 : ℝ) * (w 4 * w 12)) + ((2117 / 2500000 : ℝ) * (w 5 * w 5) + (2117 / 1250000 : ℝ) * (w 5 * w 6))) + (((3417 / 1250000 : ℝ) * (w 5 * w 7) + (3917 / 1250000 : ℝ) * (w 5 * w 8)) + ((2071 / 625000 : ℝ) * (w 5 * w 9) + ((3817 / 1250000 : ℝ) * (w 5 * w 10) + (4717 / 1250000 : ℝ) * (w 5 * w 11))))) + ((((1117 / 1250000 : ℝ) * (w 5 * w 12) + (2117 / 2500000 : ℝ) * (w 6 * w 6)) + ((3417 / 1250000 : ℝ) * (w 6 * w 7) + ((3917 / 1250000 : ℝ) * (w 6 * w 8) + (2071 / 625000 : ℝ) * (w 6 * w 9)))) + (((3817 / 1250000 : ℝ) * (w 6 * w 10) + (4717 / 1250000 : ℝ) * (w 6 * w 11)) + ((1117 / 1250000 : ℝ) * (w 6 * w 12) + ((2217 / 2500000 : ℝ) * (w 7 * w 7) + (5217 / 1250000 : ℝ) * (w 7 * w 8)))))) + (((((1471 / 625000 : ℝ) * (w 7 * w 9) + (2617 / 1250000 : ℝ) * (w 7 * w 10)) + ((4767 / 1250000 : ℝ) * (w 7 * w 11) + (3667 / 1250000 : ℝ) * (w 7 * w 12))) + (((3217 / 2500000 : ℝ) * (w 8 * w 8) + (1721 / 625000 : ℝ) * (w 8 * w 9)) + ((4367 / 1250000 : ℝ) * (w 8 * w 10) + ((4017 / 1250000 : ℝ) * (w 8 * w 11) + (1667 / 1250000 : ℝ) * (w 8 * w 12))))) + ((((3667 / 2500000 : ℝ) * (w 9 * w 9) + (1671 / 625000 : ℝ) * (w 9 * w 10)) + ((187 / 78125 : ℝ) * (w 9 * w 11) + ((549 / 156250 : ℝ) * (w 9 * w 12) + (3017 / 2500000 : ℝ) * (w 10 * w 10)))) + (((3917 / 1250000 : ℝ) * (w 10 * w 11) + (2817 / 1250000 : ℝ) * (w 10 * w 12)) + ((4817 / 2500000 : ℝ) * (w 11 * w 11) + ((1217 / 1250000 : ℝ) * (w 11 * w 12) + (5117 / 2500000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take009_0, take009_1] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take009_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take009_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  linarith only [average, bad0, bad1]
#print axioms cell009
end E128Session82f0
