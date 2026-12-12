import E128Session82f0.D1Cell000
import E128Session82f0.D1Cell001
import E128Session82f0.D1Cell002
import E128Session82f0.D1Cell003
import E128Session82f0.D1Cell004
import E128Session82f0.D1Cell005
import E128Session82f0.D1Cell006
import E128Session82f0.D1Cell007
import E128Session82f0.D1Cell008
import E128Session82f0.D1Cell009
import E128Session82f0.D1Cell010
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

theorem certified_sparse (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w) : Good w := by
  by_cases hcut0 : 0 ≤ cut0 w
  · by_cases hcut1 : 0 ≤ cut1 w
    · exact cell000 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 hcut1
    · by_cases hcut2 : 0 ≤ cut2 w
      · exact cell001 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) hcut2
      · by_cases hcut3 : 0 ≤ cut3 w
        · exact cell002 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) hcut3
        · by_cases hcut4 : 0 ≤ cut4 w
          · exact cell003 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) (neg_nonneg.mpr (le_of_not_ge hcut3)) hcut4
          · by_cases hcut5 : 0 ≤ cut5 w
            · exact cell004 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) (neg_nonneg.mpr (le_of_not_ge hcut3)) (neg_nonneg.mpr (le_of_not_ge hcut4)) hcut5
            · by_cases hcut6 : 0 ≤ cut6 w
              · exact cell005 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) (neg_nonneg.mpr (le_of_not_ge hcut3)) (neg_nonneg.mpr (le_of_not_ge hcut4)) (neg_nonneg.mpr (le_of_not_ge hcut5)) hcut6
              · by_cases hcut7 : 0 ≤ cut7 w
                · exact cell006 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) (neg_nonneg.mpr (le_of_not_ge hcut3)) (neg_nonneg.mpr (le_of_not_ge hcut4)) (neg_nonneg.mpr (le_of_not_ge hcut5)) (neg_nonneg.mpr (le_of_not_ge hcut6)) hcut7
                · exact cell007 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 hcut0 (neg_nonneg.mpr (le_of_not_ge hcut1)) (neg_nonneg.mpr (le_of_not_ge hcut2)) (neg_nonneg.mpr (le_of_not_ge hcut3)) (neg_nonneg.mpr (le_of_not_ge hcut4)) (neg_nonneg.mpr (le_of_not_ge hcut5)) (neg_nonneg.mpr (le_of_not_ge hcut6)) (neg_nonneg.mpr (le_of_not_ge hcut7))
  · by_cases hcut8 : 0 ≤ cut8 w
    · exact cell008 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 (neg_nonneg.mpr (le_of_not_ge hcut0)) hcut8
    · by_cases hcut9 : 0 ≤ cut9 w
      · exact cell009 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 (neg_nonneg.mpr (le_of_not_ge hcut0)) (neg_nonneg.mpr (le_of_not_ge hcut8)) hcut9
      · exact cell010 w hw h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 (neg_nonneg.mpr (le_of_not_ge hcut0)) (neg_nonneg.mpr (le_of_not_ge hcut8)) (neg_nonneg.mpr (le_of_not_ge hcut9))
#print axioms certified_sparse
end E128Session82f0
