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

def take008_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take008_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take008_2 (w : W) : W := fun i => match i.val with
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

theorem cell008 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h35 : 0 ≤ cut8 w) : Good w := by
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
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take008_0 w i ∧ take008_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take008_0 w) = mass w / 2 := by
    norm_num [mass, take008_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut8 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take008_1 w i ∧ take008_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take008_1 w) = mass w / 2 := by
    norm_num [mass, take008_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take008_2 w i ∧ take008_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take008_2 w) = mass w / 2 := by
    norm_num [mass, take008_2] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((27 / 625 : ℝ) * (energy (take008_0 w)) + ((1419 / 2500 : ℝ) * (energy (take008_1 w)) + (973 / 2500 : ℝ) * (energy (take008_2 w)))) := by
    calc
      0 ≤ ((((((((4513 / 10000 : ℝ) * ((w 0) * (f19 w)) + (11 / 50 : ℝ) * ((w 1) * (f15 w))) + ((1743 / 1250 : ℝ) * ((w 2) * (f2 w)) + ((17 / 200 : ℝ) * ((w 4) * (f0 w)) + (9 / 100 : ℝ) * ((w 4) * (f2 w))))) + (((349 / 2000 : ℝ) * ((w 4) * (f4 w)) + (493 / 10000 : ℝ) * ((w 4) * (f12 w))) + ((313 / 2500 : ℝ) * ((w 4) * (f14 w)) + ((123 / 5000 : ℝ) * ((w 4) * ((-(cut0 w)))) + (199 / 2500 : ℝ) * ((w 5) * (f19 w)))))) + ((((163 / 2500 : ℝ) * ((w 7) * (f7 w)) + (897 / 2000 : ℝ) * ((w 10) * (f8 w))) + ((1343 / 10000 : ℝ) * ((w 10) * (f10 w)) + ((2079 / 5000 : ℝ) * ((w 12) * (f10 w)) + (231 / 2000 : ℝ) * ((w 12) * (f19 w))))) + (((631 / 2500 : ℝ) * ((f0 w) * (f15 w)) + ((23 / 200 : ℝ) * ((f0 w) * (f20 w)) + (973 / 5000 : ℝ) * ((f0 w) * ((-(cut0 w)))))) + ((1513 / 5000 : ℝ) * ((f1 w) * (f6 w)) + ((321 / 625 : ℝ) * ((f1 w) * (f7 w)) + (2591 / 5000 : ℝ) * ((f1 w) * (f19 w))))))) + (((((1297 / 10000 : ℝ) * ((f1 w) * (f20 w)) + (197 / 5000 : ℝ) * ((f2 w) * (f2 w))) + ((11631 / 10000 : ℝ) * ((f2 w) * (f3 w)) + ((2919 / 10000 : ℝ) * ((f2 w) * (f5 w)) + (129 / 2000 : ℝ) * ((f2 w) * (f6 w))))) + (((561 / 5000 : ℝ) * ((f2 w) * (f8 w)) + ((10337 / 10000 : ℝ) * ((f2 w) * (f9 w)) + (1227 / 10000 : ℝ) * ((f2 w) * (f11 w)))) + ((771 / 2000 : ℝ) * ((f2 w) * (f13 w)) + ((287 / 10000 : ℝ) * ((f2 w) * (f17 w)) + (91 / 2500 : ℝ) * ((f2 w) * ((-(cut0 w)))))))) + ((((217 / 1000 : ℝ) * ((f3 w) * (f10 w)) + (2337 / 10000 : ℝ) * ((f3 w) * (f20 w))) + ((1729 / 10000 : ℝ) * ((f4 w) * (f6 w)) + ((973 / 2500 : ℝ) * ((f4 w) * (f10 w)) + (213 / 5000 : ℝ) * ((f4 w) * (f14 w))))) + (((4671 / 10000 : ℝ) * ((f4 w) * (f15 w)) + ((379 / 1250 : ℝ) * ((f4 w) * (f19 w)) + (201 / 2500 : ℝ) * ((f5 w) * (f10 w)))) + ((1581 / 10000 : ℝ) * ((f6 w) * (f6 w)) + ((717 / 5000 : ℝ) * ((f6 w) * (f16 w)) + (199 / 1250 : ℝ) * ((f6 w) * (f18 w)))))))) + ((((((2217 / 5000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (17 / 1250 : ℝ) * ((f6 w) * (cut8 w))) + ((1243 / 5000 : ℝ) * ((f7 w) * (f7 w)) + ((2147 / 5000 : ℝ) * ((f7 w) * (f9 w)) + (4447 / 10000 : ℝ) * ((f7 w) * (f13 w))))) + (((97 / 10000 : ℝ) * ((f7 w) * (f16 w)) + ((237 / 10000 : ℝ) * ((f7 w) * (f17 w)) + (2113 / 5000 : ℝ) * ((f7 w) * (f20 w)))) + ((46 / 625 : ℝ) * ((f7 w) * ((-(cut0 w)))) + ((8127 / 10000 : ℝ) * ((f7 w) * (cut8 w)) + (2633 / 10000 : ℝ) * ((f8 w) * (f10 w)))))) + ((((1069 / 2500 : ℝ) * ((f8 w) * (f13 w)) + (227 / 2000 : ℝ) * ((f8 w) * (f14 w))) + ((2077 / 10000 : ℝ) * ((f8 w) * (f15 w)) + ((137 / 1250 : ℝ) * ((f8 w) * (f18 w)) + (124 / 125 : ℝ) * ((f8 w) * (f19 w))))) + (((2757 / 10000 : ℝ) * ((f8 w) * (f20 w)) + ((203 / 625 : ℝ) * ((f8 w) * (cut8 w)) + (1817 / 5000 : ℝ) * ((f9 w) * (f20 w)))) + ((211 / 1250 : ℝ) * ((f10 w) * (f10 w)) + ((649 / 2500 : ℝ) * ((f10 w) * (f11 w)) + (3 / 2500 : ℝ) * ((f10 w) * (f14 w))))))) + (((((197 / 400 : ℝ) * ((f10 w) * (f15 w)) + (369 / 2000 : ℝ) * ((f10 w) * (f20 w))) + ((1427 / 2000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + ((1817 / 5000 : ℝ) * ((f11 w) * (f19 w)) + (2371 / 5000 : ℝ) * ((f12 w) * (f15 w))))) + (((59 / 1250 : ℝ) * ((f12 w) * (f20 w)) + ((649 / 10000 : ℝ) * ((f12 w) * ((-(cut0 w)))) + (519 / 2000 : ℝ) * ((f13 w) * (f17 w)))) + ((3081 / 5000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + ((89 / 2500 : ℝ) * ((f14 w) * (f15 w)) + (1459 / 10000 : ℝ) * ((f14 w) * (f17 w)))))) + ((((709 / 10000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (23 / 200 : ℝ) * ((f16 w) * (f20 w))) + ((519 / 2000 : ℝ) * ((f17 w) * (f17 w)) + ((253 / 5000 : ℝ) * ((f19 w) * (f19 w)) + (1567 / 1250 : ℝ) * ((f19 w) * ((-(cut0 w))))))) + (((4643 / 10000 : ℝ) * ((f19 w) * (cut8 w)) + ((1881 / 2000 : ℝ) * (((-(cut0 w))) * (cut8 w)) + (27697 / 25000000 : ℝ) * (w 0 * w 0))) + ((28147 / 12500000 : ℝ) * (w 0 * w 1) + ((6943 / 3125000 : ℝ) * (w 0 * w 2) + (13961 / 6250000 : ℝ) * (w 0 * w 3)))))))) + (((((((6943 / 3125000 : ℝ) * (w 0 * w 4) + (3159 / 1562500 : ℝ) * (w 0 * w 5)) + ((22797 / 12500000 : ℝ) * (w 0 * w 6) + ((12661 / 6250000 : ℝ) * (w 0 * w 7) + (11311 / 6250000 : ℝ) * (w 0 * w 8)))) + (((13761 / 6250000 : ℝ) * (w 0 * w 9) + (25447 / 12500000 : ℝ) * (w 0 * w 10)) + ((6243 / 3125000 : ℝ) * (w 0 * w 11) + ((24947 / 12500000 : ℝ) * (w 0 * w 12) + (26097 / 25000000 : ℝ) * (w 1 * w 1))))) + ((((6743 / 3125000 : ℝ) * (w 1 * w 2) + (13561 / 6250000 : ℝ) * (w 1 * w 3)) + ((27993 / 3125000 : ℝ) * (w 1 * w 4) + ((3059 / 1562500 : ℝ) * (w 1 * w 5) + (24497 / 12500000 : ℝ) * (w 1 * w 6)))) + (((6443 / 3125000 : ℝ) * (w 1 * w 7) + ((12161 / 6250000 : ℝ) * (w 1 * w 8) + (13361 / 6250000 : ℝ) * (w 1 * w 9))) + ((25897 / 12500000 : ℝ) * (w 1 * w 10) + ((12711 / 6250000 : ℝ) * (w 1 * w 11) + (25397 / 12500000 : ℝ) * (w 1 * w 12)))))) + (((((27847 / 25000000 : ℝ) * (w 2 * w 2) + (26747 / 12500000 : ℝ) * (w 2 * w 3)) + ((26597 / 12500000 : ℝ) * (w 2 * w 4) + ((25347 / 12500000 : ℝ) * (w 2 * w 5) + (6343 / 3125000 : ℝ) * (w 2 * w 6)))) + (((25397 / 12500000 : ℝ) * (w 2 * w 7) + ((26447 / 12500000 : ℝ) * (w 2 * w 8) + (26347 / 12500000 : ℝ) * (w 2 * w 9))) + ((12761 / 6250000 : ℝ) * (w 2 * w 10) + ((26297 / 12500000 : ℝ) * (w 2 * w 11) + (821 / 390625 : ℝ) * (w 2 * w 12))))) + ((((25647 / 25000000 : ℝ) * (w 3 * w 3) + (25497 / 12500000 : ℝ) * (w 3 * w 4)) + ((24247 / 12500000 : ℝ) * (w 3 * w 5) + ((12761 / 6250000 : ℝ) * (w 3 * w 6) + (25547 / 12500000 : ℝ) * (w 3 * w 7)))) + (((27847 / 12500000 : ℝ) * (w 3 * w 8) + ((26497 / 12500000 : ℝ) * (w 3 * w 9) + (3209 / 1562500 : ℝ) * (w 3 * w 10))) + ((26447 / 12500000 : ℝ) * (w 3 * w 11) + ((13211 / 6250000 : ℝ) * (w 3 * w 12) + (25347 / 25000000 : ℝ) * (w 4 * w 4))))))) + ((((((25347 / 12500000 : ℝ) * (w 4 * w 5) + (2123311 / 6250000 : ℝ) * (w 4 * w 6)) + ((25397 / 12500000 : ℝ) * (w 4 * w 7) + ((27697 / 12500000 : ℝ) * (w 4 * w 8) + (26347 / 12500000 : ℝ) * (w 4 * w 9)))) + (((12761 / 6250000 : ℝ) * (w 4 * w 10) + ((26297 / 12500000 : ℝ) * (w 4 * w 11) + (821 / 390625 : ℝ) * (w 4 * w 12))) + ((25347 / 25000000 : ℝ) * (w 5 * w 5) + ((871 / 390625 : ℝ) * (w 5 * w 6) + (27897 / 12500000 : ℝ) * (w 5 * w 7))))) + ((((27697 / 12500000 : ℝ) * (w 5 * w 8) + (26347 / 12500000 : ℝ) * (w 5 * w 9)) + ((12761 / 6250000 : ℝ) * (w 5 * w 10) + ((27547 / 12500000 : ℝ) * (w 5 * w 11) + (821 / 390625 : ℝ) * (w 5 * w 12)))) + (((27897 / 25000000 : ℝ) * (w 6 * w 6) + ((13961 / 6250000 : ℝ) * (w 6 * w 7) + (12611 / 6250000 : ℝ) * (w 6 * w 8))) + ((6593 / 3125000 : ℝ) * (w 6 * w 9) + ((26797 / 12500000 : ℝ) * (w 6 * w 10) + (6893 / 3125000 : ℝ) * (w 6 * w 11)))))) + (((((26297 / 12500000 : ℝ) * (w 6 * w 12) + (25447 / 25000000 : ℝ) * (w 7 * w 7)) + ((27747 / 12500000 : ℝ) * (w 7 * w 8) + ((25147 / 12500000 : ℝ) * (w 7 * w 9) + (13411 / 6250000 : ℝ) * (w 7 * w 10)))) + (((26347 / 12500000 : ℝ) * (w 7 * w 11) + ((6893 / 3125000 : ℝ) * (w 7 * w 12) + (22547 / 25000000 : ℝ) * (w 8 * w 8))) + ((27447 / 12500000 : ℝ) * (w 8 * w 9) + ((871 / 390625 : ℝ) * (w 8 * w 10) + (24897 / 12500000 : ℝ) * (w 8 * w 11))))) + ((((6843 / 3125000 : ℝ) * (w 8 * w 12) + (24847 / 25000000 : ℝ) * (w 9 * w 9)) + ((13261 / 6250000 : ℝ) * (w 9 * w 10) + ((24797 / 12500000 : ℝ) * (w 9 * w 11) + (13011 / 6250000 : ℝ) * (w 9 * w 12)))) + (((25697 / 25000000 : ℝ) * (w 10 * w 10) + ((3309 / 1562500 : ℝ) * (w 10 * w 11) + (26447 / 12500000 : ℝ) * (w 10 * w 12))) + ((24747 / 25000000 : ℝ) * (w 11 * w 11) + ((13611 / 6250000 : ℝ) * (w 11 * w 12) + (24697 / 25000000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take008_0, take008_1, take008_2] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take008_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take008_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take008_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  linarith only [average, bad0, bad1, bad2]
#print axioms cell008
end E128Session82f0
