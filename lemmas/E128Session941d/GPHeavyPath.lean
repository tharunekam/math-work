import GPRealRoot

set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace GPathReal

/-- Real sparse halves on the eleven labeled vertices of the Grötzsch graph.
The sixteen independence bounds are for its maximal independent sets. -/
theorem heavy_path_sparse_half (w : W) (hn : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (h165 : w 0 + w 2 + w 5 + w 7 ≤ 2 / 5)
    (h297 : w 0 + w 3 + w 5 + w 8 ≤ 2 / 5)
    (h330 : w 1 + w 3 + w 6 + w 8 ≤ 2 / 5)
    (h360 : w 3 + w 5 + w 6 + w 8 ≤ 2 / 5)
    (h417 : w 0 + w 5 + w 7 + w 8 ≤ 2 / 5)
    (h594 : w 1 + w 4 + w 6 + w 9 ≤ 2 / 5)
    (h660 : w 2 + w 4 + w 7 + w 9 ≤ 2 / 5)
    (h676 : w 2 + w 5 + w 7 + w 9 ≤ 2 / 5)
    (h720 : w 4 + w 6 + w 7 + w 9 ≤ 2 / 5)
    (h834 : w 1 + w 6 + w 8 + w 9 ≤ 2 / 5)
    (h992 : w 5 + w 6 + w 7 + w 8 + w 9 ≤ 2 / 5)
    (h1029 : w 0 + w 2 + w 10 ≤ 2 / 5)
    (h1033 : w 0 + w 3 + w 10 ≤ 2 / 5)
    (h1034 : w 1 + w 3 + w 10 ≤ 2 / 5)
    (h1042 : w 1 + w 4 + w 10 ≤ 2 / 5)
    (h1044 : w 2 + w 4 + w 10 ≤ 2 / 5)
    (hh : 1 / 2 ≤ w 0 + w 1 + w 7 + w 9) :
    ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧ mass h = 1 / 2 ∧ Extreme w h ∧ energy h ≤ 1 / 25 := by
  have heq : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 = 1 := hm
  have result : Half w := by
    by_cases ho : w 1 ≤ w 0
    · apply GPRealRoot w
      constructor
      · exact hn 0
      · exact hn 1
      · exact hn 2
      · exact hn 3
      · exact hn 4
      · exact hn 5
      · exact hn 6
      · exact hn 7
      · exact hn 8
      · exact hn 9
      · exact hn 10
      ·
        linarith only [h165, heq]
      ·
        linarith only [h297, heq]
      ·
        linarith only [h330, heq]
      ·
        linarith only [h360, heq]
      ·
        linarith only [h417, heq]
      ·
        linarith only [h594, heq]
      ·
        linarith only [h660, heq]
      ·
        linarith only [h676, heq]
      ·
        linarith only [h720, heq]
      ·
        linarith only [h834, heq]
      ·
        linarith only [h992, heq]
      ·
        linarith only [h1029, heq]
      ·
        linarith only [h1033, heq]
      ·
        linarith only [h1034, heq]
      ·
        linarith only [h1042, heq]
      ·
        linarith only [h1044, heq]
      ·
        linarith only [hh, heq]
      ·
        linarith only [ho]
    · apply unreflect
      apply GPRealRoot (fun i => w (reflect i))
      constructor
      · exact hn 1
      · exact hn 0
      · exact hn 4
      · exact hn 3
      · exact hn 2
      · exact hn 6
      · exact hn 5
      · exact hn 9
      · exact hn 8
      · exact hn 7
      · exact hn 10
      · change 0 ≤ (-3 / 5) * (w 1) + (2 / 5) * (w 0) + (-3 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (2 / 5) * (w 5) + (-3 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h594, heq]
      · change 0 ≤ (-3 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (-3 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (-3 / 5) * (w 8) + (2 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h330, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (-3 / 5) * (w 0) + (2 / 5) * (w 4) + (-3 / 5) * (w 3) + (2 / 5) * (w 2) + (2 / 5) * (w 6) + (-3 / 5) * (w 5) + (2 / 5) * (w 9) + (-3 / 5) * (w 8) + (2 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h297, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (-3 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (-3 / 5) * (w 5) + (2 / 5) * (w 9) + (-3 / 5) * (w 8) + (2 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h360, heq]
      · change 0 ≤ (-3 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (2 / 5) * (w 5) + (-3 / 5) * (w 9) + (-3 / 5) * (w 8) + (2 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h834, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (-3 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (-3 / 5) * (w 2) + (2 / 5) * (w 6) + (-3 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h165, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (-3 / 5) * (w 4) + (2 / 5) * (w 3) + (-3 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (-3 / 5) * (w 9) + (2 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h660, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (-3 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (2 / 5) * (w 5) + (-3 / 5) * (w 9) + (2 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h720, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (-3 / 5) * (w 2) + (2 / 5) * (w 6) + (-3 / 5) * (w 5) + (-3 / 5) * (w 9) + (2 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h676, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (-3 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (2 / 5) * (w 6) + (-3 / 5) * (w 5) + (2 / 5) * (w 9) + (-3 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h417, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (-3 / 5) * (w 6) + (-3 / 5) * (w 5) + (-3 / 5) * (w 9) + (-3 / 5) * (w 8) + (-3 / 5) * (w 7) + (2 / 5) * (w 10)
        linarith only [h992, heq]
      · change 0 ≤ (-3 / 5) * (w 1) + (2 / 5) * (w 0) + (-3 / 5) * (w 4) + (2 / 5) * (w 3) + (2 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (-3 / 5) * (w 10)
        linarith only [h1042, heq]
      · change 0 ≤ (-3 / 5) * (w 1) + (2 / 5) * (w 0) + (2 / 5) * (w 4) + (-3 / 5) * (w 3) + (2 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (-3 / 5) * (w 10)
        linarith only [h1034, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (-3 / 5) * (w 0) + (2 / 5) * (w 4) + (-3 / 5) * (w 3) + (2 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (-3 / 5) * (w 10)
        linarith only [h1033, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (-3 / 5) * (w 0) + (2 / 5) * (w 4) + (2 / 5) * (w 3) + (-3 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (-3 / 5) * (w 10)
        linarith only [h1029, heq]
      · change 0 ≤ (2 / 5) * (w 1) + (2 / 5) * (w 0) + (-3 / 5) * (w 4) + (2 / 5) * (w 3) + (-3 / 5) * (w 2) + (2 / 5) * (w 6) + (2 / 5) * (w 5) + (2 / 5) * (w 9) + (2 / 5) * (w 8) + (2 / 5) * (w 7) + (-3 / 5) * (w 10)
        linarith only [h1044, heq]
      · change 0 ≤ (1 / 2) * (w 1) + (1 / 2) * (w 0) + (-1 / 2) * (w 4) + (-1 / 2) * (w 3) + (-1 / 2) * (w 2) + (-1 / 2) * (w 6) + (-1 / 2) * (w 5) + (1 / 2) * (w 9) + (-1 / 2) * (w 8) + (1 / 2) * (w 7) + (-1 / 2) * (w 10)
        linarith only [hh, heq]
      · change 0 ≤ w 1 + (-1) * (w 0)
        linarith only [ho]
  simpa only [Half, hm, one_pow] using result
end GPathReal
