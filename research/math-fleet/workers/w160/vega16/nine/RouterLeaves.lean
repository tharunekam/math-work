import Mathlib

namespace W160NineRouting
open scoped BigOperators
open W160NineMeaning W160LinearMeaning W160AllCells

theorem solve_leaf_0 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_0 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 8577952144570275 (by decide +kernel)
  have h29 := h 9677732274645474 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 (dual_0 w h24 h27) h29 h16 h13 h18

theorem solve_leaf_1 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_1 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 8577952144570275 (by decide +kernel)
  have h29 := h 8622609068320350 (by decide +kernel)
  have h30 := h 8006742936283878 (by decide +kernel)
  exact region_71 w hm h12 h20 h11 h9 h27 h16 h29 h17 h30

theorem solve_leaf_2 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_2 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h28 := h 7434524409371241 (by decide +kernel)
  have h30 := h 10293598406681946 (by decide +kernel)
  exact region_70 w hm h12 h20 h11 h9 h28 h30 h16 h18 h17

theorem solve_leaf_3 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_3 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 8577952144570275 (by decide +kernel)
  have h28 := h 10865816933594583 (by decide +kernel)
  have h30 := h 8578290373245155 (by decide +kernel)
  exact region_76 w hm h12 h20 h11 h30 h28 h27 h16 h18 h17

theorem solve_leaf_4 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_4 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 8577952144570275 (by decide +kernel)
  have h29 := h 9145772624971873 (by decide +kernel)
  have h30 := h 9722050969720669 (by decide +kernel)
  exact region_103 w hm h12 h20 h1 h9 (dual_1 w h30 h27) h29 h30 h18 h17

theorem solve_leaf_5 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_5 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 8577952144570275 (by decide +kernel)
  have h29 := h 9154568717993951 (by decide +kernel)
  exact region_101 w hm h12 h20 h1 h15 h29 (dual_2 w h16 h27 h29) h16 h18 h17

theorem solve_leaf_6 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_6 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 9722389198395549 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9150238317217888 (by decide +kernel)
  have h30 := h 8314337773627234 (by decide +kernel)
  exact region_104 w hm h12 h20 h28 h9 h26 h27 h30 h17 h29

theorem solve_leaf_7 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_7 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 9722389198395549 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h30 := h 9986003569338590 (by decide +kernel)
  exact region_77 w hm h12 h20 h28 h30 h24 h26 h27 h17 h18

theorem solve_leaf_8 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_8 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 9722389198395549 (by decide +kernel)
  have h29 := h 9150103025747936 (by decide +kernel)
  have h30 := h 9145772624971873 (by decide +kernel)
  exact region_103 w hm h12 h20 h1 h9 h29 h30 (dual_3 w h27 h29) h18 h17

theorem solve_leaf_9 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_9 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h29 := h 9150103025747936 (by decide +kernel)
  have h30 := h 9154568717993951 (by decide +kernel)
  exact region_101 w hm h12 h20 h1 h15 h30 h29 h16 h18 h17

theorem solve_leaf_10 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_10 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 8314337773627234 (by decide +kernel)
  exact region_124 w hm h12 h21 h9 (dual_4 w h28 h26) h11 h29 h17 h28 h1

theorem solve_leaf_11 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_11 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9986003569338590 (by decide +kernel)
  exact region_115 w hm h12 h21 h29 h24 (dual_4 w h28 h26) h11 h17 h28 h19

theorem solve_leaf_12 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_12 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9699727875888994 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 8314337773627234 (by decide +kernel)
  have h29 := h 9150238317217888 (by decide +kernel)
  exact region_102 w hm h12 h20 h27 h25 h26 h16 h28 h17 h29

theorem solve_leaf_13 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_13 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h29 := h 9150103025747936 (by decide +kernel)
  exact region_101 w hm h12 h20 h1 h15 (dual_5 w h26 h29) h29 h16 h18 h17

theorem solve_leaf_14 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_14 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9986003569338590 (by decide +kernel)
  have h29 := h 8028062080177638 (by decide +kernel)
  exact region_75 w hm h12 h20 h27 h28 h29 h26 h16 h17 h18

theorem solve_leaf_15 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_15 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h25 := h 9699727875888994 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9986003569338590 (by decide +kernel)
  have h29 := h 10272279262788186 (by decide +kernel)
  exact region_64 w hm h12 h20 h27 (dual_6 w h28 h25) h29 h24 h16 h17 h18

theorem solve_leaf_16 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_16 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9145772624971809 (by decide +kernel)
  have h29 := h 8314337773627234 (by decide +kernel)
  exact region_124 w hm h12 h21 h9 h28 h11 h29 h17 h27 h1

theorem solve_leaf_17 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_17 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9145772624971809 (by decide +kernel)
  have h29 := h 9986003569338590 (by decide +kernel)
  exact region_115 w hm h12 h21 h29 h24 h28 h11 h17 h27 h19

theorem solve_leaf_18 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_18 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9699727875888994 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9154568717994015 (by decide +kernel)
  have h29 := h 8314337773627234 (by decide +kernel)
  exact region_123 w hm h12 h21 (dual_7 w h25 h27) h28 h16 h29 h17 h27 h1

theorem solve_leaf_19 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_19 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9154568717994015 (by decide +kernel)
  have h29 := h 9986003569338590 (by decide +kernel)
  have h30 := h 8028400308852198 (by decide +kernel)
  exact region_114 w hm h12 h21 h29 h30 h28 h16 h17 h27 h19

theorem solve_leaf_20 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_20 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h25 := h 9699727875888994 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9986003569338590 (by decide +kernel)
  have h30 := h 10271941034113626 (by decide +kernel)
  exact region_112 w hm h12 h21 (dual_8 w h29 h25 h27) h30 h24 h16 h17 h27 h19

theorem solve_leaf_21 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_21 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 8600613467076830 (by decide +kernel)
  have h26 := h 10821847203280353 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 8873092651030560 (by decide +kernel)
  exact region_93 w hm h12 h20 h27 h25 (dual_9 w h26 h27) h16 h28 h17 h15

theorem solve_leaf_22 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_22 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h25 := h 8600613467076830 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9427248691935264 (by decide +kernel)
  exact region_64 w hm h12 h20 h27 h28 (dual_10 w h25 h28) h24 h16 h17 h18

theorem solve_leaf_23 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_23 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9145772624971809 (by decide +kernel)
  have h29 := h 8314337773627234 (by decide +kernel)
  exact region_124 w hm h12 h21 h9 h28 h11 h29 h17 h27 h1

theorem solve_leaf_24 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_24 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9145772624971809 (by decide +kernel)
  have h29 := h 9986003569338590 (by decide +kernel)
  exact region_115 w hm h12 h21 h29 h24 h28 h11 h17 h27 h19

theorem solve_leaf_25 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_25 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9154568717994015 (by decide +kernel)
  have h29 := h 8873025005295648 (by decide +kernel)
  have h30 := h 9700066104563554 (by decide +kernel)
  exact region_123 w hm h12 h21 h30 h28 h16 (dual_11 w h30 h29) h17 h27 h1

theorem solve_leaf_26 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_26 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 10821847203280353 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 8873025005295648 (by decide +kernel)
  have h30 := h 8600275238402270 (by decide +kernel)
  exact region_121 w hm h12 h21 h30 h26 h16 h29 h17 h27 h15

theorem solve_leaf_27 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_27 w) : Sparse w := by
  have h1 := h 9150170671482976 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9154568717994015 (by decide +kernel)
  have h29 := h 9427316337670176 (by decide +kernel)
  have h30 := h 8314337773627234 (by decide +kernel)
  exact region_123 w hm h12 h21 (dual_12 w h30 h29) h28 h16 h30 h17 h27 h1

theorem solve_leaf_28 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_28 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9154568717994015 (by decide +kernel)
  have h30 := h 9986003569338590 (by decide +kernel)
  have h31 := h 8028400308852198 (by decide +kernel)
  exact region_114 w hm h12 h21 h30 h31 h28 h16 h17 h27 h19

theorem solve_leaf_29 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_29 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9427316337670176 (by decide +kernel)
  have h31 := h 10271941034113626 (by decide +kernel)
  exact region_112 w hm h12 h21 h29 h31 h24 h16 h17 h27 h19

theorem solve_leaf_30 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_30 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 8600613467076830 (by decide +kernel)
  have h26 := h 7478494139685471 (by decide +kernel)
  have h28 := h 10821170745931233 (by decide +kernel)
  have h29 := h 8873092651030560 (by decide +kernel)
  exact region_93 w hm h12 h20 (dual_13 w h26 h28) h25 h28 h16 h29 h17 h15

theorem solve_leaf_31 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_31 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h25 := h 8600613467076830 (by decide +kernel)
  have h26 := h 7478494139685471 (by decide +kernel)
  have h28 := h 10821170745931233 (by decide +kernel)
  have h29 := h 9427248691935264 (by decide +kernel)
  exact region_64 w hm h12 h20 (dual_13 w h26 h28) h29 (dual_10 w h25 h29) h24 h16 h17 h18

theorem solve_leaf_32 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_32 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h28 := h 7479170597034591 (by decide +kernel)
  have h29 := h 9150103025748000 (by decide +kernel)
  have h30 := h 9435780643669473 (by decide +kernel)
  exact region_98 w hm h12 h20 h29 h9 h16 h30 h17 h28 h15

theorem solve_leaf_33 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_33 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9150103025748000 (by decide +kernel)
  have h30 := h 8864560699296351 (by decide +kernel)
  exact region_99 w hm h12 h27 (dual_14 w h30 h29) h9 h16 h17 h30 h24 h15

theorem solve_leaf_34 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_34 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 7478494139685471 (by decide +kernel)
  have h29 := h 9150238317217824 (by decide +kernel)
  have h30 := h 9436118872344033 (by decide +kernel)
  exact region_122 w hm h12 h21 h9 h16 h30 h17 h29 h26 h15

theorem solve_leaf_35 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_35 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9150238317217824 (by decide +kernel)
  have h30 := h 8864222470621791 (by decide +kernel)
  exact region_99 w hm h12 h27 h30 h9 h16 h17 (dual_15 w h30 h29) h24 h15

theorem solve_leaf_36 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_36 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 8050390541407713 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9678075957184359 (by decide +kernel)
  exact region_150 w hm h10 h27 h21 h9 h28 h17 h20 (dual_16 w h27 h24) h15

theorem solve_leaf_37 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_37 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h28 := h 8622265385781465 (by decide +kernel)
  have h29 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h28 h9 h29 h20 (dual_17 w h28 h27 h23) h15

theorem solve_leaf_38 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_38 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h29 h20 (dual_18 w h27 h17 h23) h15

theorem solve_leaf_39 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_39 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h30 := h 7478172014495076 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 h30 h27 h16 h13 h18

theorem solve_leaf_40 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_40 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h29 := h 8577952144570275 (by decide +kernel)
  have h30 := h 10822169328470748 (by decide +kernel)
  exact region_73 w hm h12 h20 h11 h9 h29 (dual_19 w h16 h23 h29) h13 h30 h18

theorem solve_leaf_41 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_41 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h30 := h 8578628601919395 (by decide +kernel)
  exact region_120 w hm h12 h21 h9 (dual_20 w h27 h23) h13 h30 h11 h27 h19

theorem solve_leaf_42 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_42 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h28 := h 6862982508869799 (by decide +kernel)
  have h29 := h 9722389198395549 (by decide +kernel)
  have h30 := h 9721712741046429 (by decide +kernel)
  have h31 := h 6906962806208679 (by decide +kernel)
  exact region_84 w hm h12 h28 h30 h9 (dual_20 w h27 h23) h13 h29 h27 h31

theorem solve_leaf_43 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_43 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h28 := h 6862982508869799 (by decide +kernel)
  have h31 := h 11393378536757145 (by decide +kernel)
  exact region_81 w hm h12 h28 h19 h9 h31 (dual_20 w h27 h23) h13 h18 h27

theorem solve_leaf_44 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_44 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h28 := h 11437358834096025 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h31 := h 7434868174505956 (by decide +kernel)
  exact region_176 w hm h12 h19 h31 h28 h29 (dual_20 w h27 h23) h13 h18 h27

theorem solve_leaf_45 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_45 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  have h31 := h 10865473168459868 (by decide +kernel)
  exact region_183 w hm h12 h19 h9 h29 h25 h31 h30 h18 (dual_21 w h31 h27)

theorem solve_leaf_46 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_46 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_154 w hm h2 h30 h19 h9 h29 (dual_22 w h25 h30) h13 h18 h17

theorem solve_leaf_47 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_47 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h28 := h 11437358834096025 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h31 := h 7434868174505956 (by decide +kernel)
  exact region_177 w hm h12 h21 h31 h28 (dual_20 w h27 h23) h13 h20 h27 h29

theorem solve_leaf_48 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_48 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 9677732274645474 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  have h31 := h 10865473168459868 (by decide +kernel)
  exact region_184 w hm h12 h21 h9 h25 h31 h30 h20 (dual_21 w h31 h27) h29

theorem solve_leaf_49 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_49 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_155 w hm h2 h30 h21 h9 (dual_22 w h25 h30) h13 h20 h17 h29

theorem solve_leaf_50 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_50 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h28 := h 8028738621413153 (by decide +kernel)
  have h29 := h 9413779675027873 (by decide +kernel)
  have h30 := h 9414117903702433 (by decide +kernel)
  have h31 := h 8050728770082593 (by decide +kernel)
  exact region_109 w hm h12 h28 h29 h9 h26 h27 h17 h30 h31

theorem solve_leaf_51 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_51 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h28 := h 8028738621413153 (by decide +kernel)
  have h31 := h 10249612572883231 (by decide +kernel)
  exact region_108 w hm h12 h28 h19 h9 h31 h26 h27 h17 h18

theorem solve_leaf_52 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_52 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h29 := h 9413779675027873 (by decide +kernel)
  have h30 := h 8886223439263391 (by decide +kernel)
  exact region_80 w hm h12 h20 (dual_23 w h30 h29) h30 h24 h26 h27 h17 h18

theorem solve_leaf_53 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_53 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h31 := h 9141374578202721 (by decide +kernel)
  exact region_119 w hm h12 h21 h9 h23 h17 h27 h31 h11 h19

theorem solve_leaf_54 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_54 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h30 := h 9678070503320034 (by decide +kernel)
  have h31 := h 9158966764763103 (by decide +kernel)
  have h32 := h 9414123271100513 (by decide +kernel)
  exact region_118 w hm h12 h21 h32 h31 h23 h17 h27 h30 h19

theorem solve_leaf_55 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_55 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h29 := h 8886561667937951 (by decide +kernel)
  have h30 := h 9678070503320034 (by decide +kernel)
  have h32 := h 8886218071865311 (by decide +kernel)
  exact region_126 w hm h12 h21 h9 (dual_24 w h29 h26) h32 h17 h29 (dual_25 w h32 h30) h19

theorem solve_leaf_56 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_56 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h29 := h 8886561667937951 (by decide +kernel)
  have h31 := h 9150103025748000 (by decide +kernel)
  exact region_80 w hm h12 h20 h31 (dual_26 w h29 h31) h24 h26 h27 h17 h18

theorem solve_leaf_57 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_57 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h29 := h 8886561667937951 (by decide +kernel)
  have h30 := h 8622270839645790 (by decide +kernel)
  have h32 := h 9414117903702433 (by decide +kernel)
  exact region_126 w hm h12 h21 h9 (dual_24 w h29 h26) (dual_27 w h30 h32) h17 h29 h32 h19

theorem solve_leaf_58 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_58 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 9145704979236897 (by decide +kernel)
  have h30 := h 8622270839645790 (by decide +kernel)
  have h31 := h 9150238317217824 (by decide +kernel)
  have h32 := h 8886223439263391 (by decide +kernel)
  exact region_117 w hm h12 h21 h32 h24 (dual_4 w h31 h26) h30 h17 h31 h19

theorem solve_leaf_59 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_59 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h28 := h 10271602721552671 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  exact region_183 w hm h12 h19 h9 h29 h25 (dual_28 w h27 h28) h30 h18 h28

theorem solve_leaf_60 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_60 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_154 w hm h2 h30 h19 h9 h29 (dual_22 w h25 h30) h13 h18 h17

theorem solve_leaf_61 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_61 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 8622609068320350 (by decide +kernel)
  have h28 := h 10271602721552671 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  exact region_184 w hm h12 h21 h9 h25 (dual_28 w h27 h28) h30 h20 h28 h29

theorem solve_leaf_62 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_62 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_155 w hm h2 h30 h21 h9 (dual_22 w h25 h30) h13 h20 h17 h29

theorem solve_leaf_63 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_63 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 9436118872344033 (by decide +kernel)
  have h28 := h 9414117903702433 (by decide +kernel)
  have h29 := h 9413779675027873 (by decide +kernel)
  have h31 := h 8050728770082593 (by decide +kernel)
  exact region_107 w hm h12 (dual_29 w h25 h26) h29 (dual_30 w h27 h29) h26 h23 h17 h28 h31

theorem solve_leaf_64 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_64 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 9436118872344033 (by decide +kernel)
  have h29 := h 9413779675027873 (by decide +kernel)
  have h31 := h 10249612572883231 (by decide +kernel)
  exact region_105 w hm h12 (dual_29 w h25 h26) h19 (dual_30 w h27 h29) h26 h31 h23 h17 h18

theorem solve_leaf_65 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_65 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  have h31 := h 9145772641749024 (by decide +kernel)
  exact region_154 w hm h2 (dual_31 w h17 h26 h30) h19 h9 h31 h30 h13 h18 h17

theorem solve_leaf_66 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_66 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  have h31 := h 9154568701216800 (by decide +kernel)
  exact region_155 w hm h2 (dual_31 w h17 h26 h30) h21 h9 h30 h13 h20 h17 h31

theorem solve_leaf_67 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_67 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h31 := h 9141374578202721 (by decide +kernel)
  exact region_119 w hm h12 h21 h9 h23 h17 (dual_32 w h23 h26) h31 h11 h19

theorem solve_leaf_68 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_68 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h28 := h 9414117903702433 (by decide +kernel)
  have h30 := h 9414123271100513 (by decide +kernel)
  have h31 := h 9158966764763103 (by decide +kernel)
  exact region_118 w hm h12 h21 h30 h31 h23 h17 (dual_32 w h23 h26) (dual_33 w h30 h28) h19

theorem solve_leaf_69 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_69 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h28 := h 9414117903702433 (by decide +kernel)
  have h29 := h 8886561667937951 (by decide +kernel)
  have h30 := h 8886218071865311 (by decide +kernel)
  have h31 := h 8864233206707876 (by decide +kernel)
  exact region_126 w hm h12 h21 h9 h31 h30 h17 h29 h28 h19

theorem solve_leaf_70 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_70 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h27 := h 9436118872344033 (by decide +kernel)
  have h28 := h 9414117903702433 (by decide +kernel)
  have h29 := h 8886561667937951 (by decide +kernel)
  have h31 := h 9436108136257948 (by decide +kernel)
  exact region_125 w hm h12 h21 h27 h31 h23 h17 h29 h28 h19

theorem solve_leaf_71 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_71 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h30 := h 9141374578202721 (by decide +kernel)
  exact region_119 w hm h12 h21 h9 h23 h17 (dual_32 w h23 h26) h30 h11 h19

theorem solve_leaf_72 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_72 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h28 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9158966764763103 (by decide +kernel)
  have h31 := h 9678070503320034 (by decide +kernel)
  exact region_118 w hm h12 h21 (dual_34 w h28 h31) h30 h23 h17 (dual_32 w h23 h26) h31 h19

theorem solve_leaf_73 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_73 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h28 := h 8886223439263391 (by decide +kernel)
  have h29 := h 9145772624971809 (by decide +kernel)
  have h31 := h 8622270839645790 (by decide +kernel)
  exact region_117 w hm h12 h21 h28 h24 h29 h31 h17 (dual_35 w h26 h29) h19

theorem solve_leaf_74 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_74 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h28 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h31 := h 10227622340328036 (by decide +kernel)
  exact region_78 w hm h12 h20 h30 h28 h31 h26 h23 h17 h18

theorem solve_leaf_75 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_75 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h27 := h 9436118872344033 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h31 := h 8072719002637788 (by decide +kernel)
  exact region_65 w hm h12 h20 h30 (dual_36 w h27 h30) h31 h24 h23 h17 h18

theorem solve_leaf_76 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_76 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h28 := h 8886223439263391 (by decide +kernel)
  have h29 := h 9154568717994015 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  have h31 := h 10227960569002596 (by decide +kernel)
  exact region_116 w hm h12 h21 h28 h31 h29 h23 h17 h30 h19

theorem solve_leaf_77 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_77 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h27 := h 9436118872344033 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  have h31 := h 8072380773963228 (by decide +kernel)
  exact region_113 w hm h12 h21 h27 h31 h24 h23 h17 h30 h19

theorem solve_leaf_78 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_78 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h31 := h 9414117903702433 (by decide +kernel)
  have h32 := h 8050728770082593 (by decide +kernel)
  exact region_107 w hm h12 (dual_29 w h25 h26) (dual_37 w h27 h30) h30 h26 h23 h17 h31 h32

theorem solve_leaf_79 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_79 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h32 := h 10249612572883231 (by decide +kernel)
  exact region_105 w hm h12 (dual_29 w h25 h26) h19 h30 h26 h32 h23 h17 h18

theorem solve_leaf_80 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_80 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h31 := h 8886223439263391 (by decide +kernel)
  have h32 := h 10227622340328036 (by decide +kernel)
  exact region_78 w hm h12 h20 (dual_38 w h31 h27 h30) h31 h32 h26 h23 h17 h18

theorem solve_leaf_81 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_81 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h31 := h 8886223439263391 (by decide +kernel)
  have h32 := h 8072719002637788 (by decide +kernel)
  exact region_65 w hm h12 h20 (dual_38 w h31 h27 h30) (dual_39 w h31 h30) h32 h24 h23 h17 h18

theorem solve_leaf_82 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_82 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  have h32 := h 9435780643669473 (by decide +kernel)
  exact region_65 w hm h12 h20 (dual_40 w h27 h32) h32 (dual_41 w h32 h30) h24 h23 h17 h18

theorem solve_leaf_83 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_83 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h28 := h 10821170745931233 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  have h31 := h 8600285974488675 (by decide +kernel)
  have h32 := h 8864560699296351 (by decide +kernel)
  exact region_96 w hm h12 (dual_42 w h9 h25) h27 h30 h28 h23 h17 h32 h31

theorem solve_leaf_84 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_84 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h28 := h 10821170745931233 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  have h31 := h 9700055368477149 (by decide +kernel)
  exact region_94 w hm h12 (dual_42 w h9 h25) h19 h30 h28 h31 h23 h17 h18

theorem solve_leaf_85 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_85 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  exact region_154 w hm h2 (dual_31 w h17 h26 h29) h19 h9 h30 h29 h13 h18 h17

theorem solve_leaf_86 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_86 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9154636363728927 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  exact region_155 w hm h2 (dual_31 w h17 h26 h29) h21 h9 h29 h13 h20 h17 h30

theorem solve_leaf_87 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_87 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h27 := h 8864222470621791 (by decide +kernel)
  have h28 := h 7479170597034591 (by decide +kernel)
  have h30 := h 8600285974488675 (by decide +kernel)
  exact region_100 w hm h12 (dual_42 w h9 h25) h27 h9 h23 h17 h28 h24 h30

theorem solve_leaf_88 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_88 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h30 := h 9700055368477149 (by decide +kernel)
  have h31 := h 6929285900040354 (by decide +kernel)
  exact region_90 w hm h12 (dual_42 w h9 h25) h19 h9 h30 h23 h17 h31 h15

theorem solve_leaf_89 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_89 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 8006410160183078 (by decide +kernel)
  have h28 := h 7479170597034591 (by decide +kernel)
  have h31 := h 11371055442925470 (by decide +kernel)
  exact region_88 w hm h12 (dual_42 w h9 h25) h19 h9 h28 h31 h23 h17 h18

theorem solve_leaf_90 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_90 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h28 := h 7479170597034591 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  exact region_154 w hm h2 (dual_43 w h28 h17 h9 h29) h19 h9 h30 h29 h13 h18 h17

theorem solve_leaf_91 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_91 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h28 := h 7479170597034591 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  exact region_155 w hm h2 (dual_43 w h28 h17 h9 h29) h21 h9 h29 h13 h20 h17 h30

theorem solve_leaf_92 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_92 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h27 := h 8028738621413153 (by decide +kernel)
  have h29 := h 9414117903702433 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h31 := h 9413779675027873 (by decide +kernel)
  have h32 := h 8050728770082593 (by decide +kernel)
  exact region_107 w hm h12 h27 h31 h30 (dual_44 w h25 h27) h23 h17 h29 h32

theorem solve_leaf_93 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_93 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h27 := h 8028738621413153 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h32 := h 10249612572883231 (by decide +kernel)
  exact region_105 w hm h12 h27 h19 h30 (dual_44 w h25 h27) h32 h23 h17 h18

theorem solve_leaf_94 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_94 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h29 := h 9414117903702433 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  have h31 := h 8886561667937951 (by decide +kernel)
  exact region_125 w hm h12 h21 (dual_45 w h31 h30) (dual_46 w h25 h21) h23 h17 h31 h29 h19

theorem solve_leaf_95 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_95 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h29 := h 9414117903702433 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  have h31 := h 9436118872344033 (by decide +kernel)
  exact region_125 w hm h12 h21 h31 (dual_46 w h25 h21) h23 h17 (dual_47 w h30 h31) h29 h19

theorem solve_leaf_96 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_96 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h29 := h 9414117903702433 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  have h31 := h 8864222470621791 (by decide +kernel)
  have h32 := h 10821170745931233 (by decide +kernel)
  exact region_96 w hm h12 h26 h31 h30 h32 h23 h17 (dual_48 w h30 h29) h28

theorem solve_leaf_97 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_97 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h31 := h 8864222470621791 (by decide +kernel)
  have h32 := h 7479170597034591 (by decide +kernel)
  exact region_100 w hm h12 h26 h31 h9 h23 h17 h32 h24 h28

theorem solve_leaf_98 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_98 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h27 := h 8028738621413153 (by decide +kernel)
  have h29 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h32 := h 10227622340328036 (by decide +kernel)
  exact region_78 w hm h12 h20 h30 h29 h32 (dual_44 w h25 h27) h23 h17 h18

theorem solve_leaf_99 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_99 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h31 := h 9435780643669473 (by decide +kernel)
  have h32 := h 8072719002637788 (by decide +kernel)
  exact region_65 w hm h12 h20 h30 h31 h32 h24 h23 h17 h18

theorem solve_leaf_100 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_100 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h29 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h31 := h 8864560699296351 (by decide +kernel)
  have h32 := h 10821170745931233 (by decide +kernel)
  exact region_96 w hm h12 h26 (dual_14 w h31 h30) (dual_49 w h29 h31) h32 h23 h17 h31 h28

theorem solve_leaf_101 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_101 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  have h31 := h 8864560699296351 (by decide +kernel)
  have h32 := h 7479170597034591 (by decide +kernel)
  exact region_100 w hm h12 h26 (dual_14 w h31 h30) h9 h23 h17 h32 h24 h28

theorem solve_leaf_102 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_102 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h29 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  have h32 := h 10227960569002596 (by decide +kernel)
  exact region_116 w hm h12 h21 h29 h32 (dual_50 w h25 h29 h21) h23 h17 h30 h19

theorem solve_leaf_103 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_103 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  have h31 := h 9436118872344033 (by decide +kernel)
  have h32 := h 8072380773963228 (by decide +kernel)
  exact region_113 w hm h12 h21 h31 h32 h24 h23 h17 h30 h19

theorem solve_leaf_104 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_104 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h29 := h 8886223439263391 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  have h31 := h 8864222470621791 (by decide +kernel)
  have h32 := h 10821170745931233 (by decide +kernel)
  exact region_96 w hm h12 h26 h31 (dual_51 w h29 h31 h30) h32 h23 h17 (dual_15 w h31 h30) h28

theorem solve_leaf_105 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_105 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h24 := h 10249950801558111 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h31 := h 8864222470621791 (by decide +kernel)
  have h32 := h 7479170597034591 (by decide +kernel)
  exact region_100 w hm h12 h26 h31 h9 h23 h17 h32 h24 h28

theorem solve_leaf_106 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_106 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h27 := h 8028738621413153 (by decide +kernel)
  have h28 := h 9700055368477149 (by decide +kernel)
  have h30 := h 9699727875888994 (by decide +kernel)
  exact region_105 w hm h12 h27 h19 h30 (dual_44 w h25 h27) (dual_52 w h28 h30) h23 h17 h18

theorem solve_leaf_107 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_107 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9700055368477149 (by decide +kernel)
  have h29 := h 10821170745931233 (by decide +kernel)
  have h30 := h 8600613467076830 (by decide +kernel)
  exact region_94 w hm h12 h26 h19 h30 h29 h28 h23 h17 h18

theorem solve_leaf_108 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_108 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9700055368477149 (by decide +kernel)
  have h30 := h 6929285900040354 (by decide +kernel)
  exact region_90 w hm h12 h26 h19 h9 h28 h23 h17 h30 h15

theorem solve_leaf_109 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_109 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h29 := h 7479170597034591 (by decide +kernel)
  have h30 := h 11371055442925470 (by decide +kernel)
  exact region_88 w hm h12 h26 h19 h9 h29 h30 h23 h17 h18

theorem solve_leaf_110 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_110 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h27 := h 10271602721552671 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  exact region_181 w hm h12 h19 h26 h25 h28 (dual_53 w h27 h23) h30 h18 h27

theorem solve_leaf_111 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_111 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h27 := h 10271602721552671 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9150170688002080 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_152 w hm h2 h30 h19 (dual_54 w h26 h30) h29 h28 (dual_53 w h27 h23) h18 h17

theorem solve_leaf_112 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_112 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_55 w h25 h29) h19 h9 h28 h29 h13 h18 h17

theorem solve_leaf_113 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_113 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h27 := h 10271602721552671 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8578290457130915 (by decide +kernel)
  exact region_182 w hm h12 h21 h26 h25 (dual_53 w h27 h23) h30 h20 h27 h28

theorem solve_leaf_114 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_114 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h27 := h 10271602721552671 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9150170688002080 (by decide +kernel)
  have h30 := h 9722050885834909 (by decide +kernel)
  exact region_153 w hm h2 h30 h21 (dual_54 w h26 h30) h29 (dual_53 w h27 h23) h20 h17 h28

theorem solve_leaf_115 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_115 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 10293931182782746 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  exact region_155 w hm h2 (dual_55 w h25 h29) h21 h9 h29 h13 h20 h17 h28

theorem solve_leaf_116 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_116 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 9722056253233314 (by decide +kernel)
  exact region_149 w hm h10 h26 h19 h9 h27 (dual_56 w h16 h23 h27) (dual_57 w h30 h29) h18 h30

theorem solve_leaf_117 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_117 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 8578285089732510 (by decide +kernel)
  exact region_144 w hm h10 h26 h19 h9 h30 h15 (dual_58 w h30 h16 h23 h15) h29 h18

theorem solve_leaf_118 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_118 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h30 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 h26 h19 h9 h27 (dual_56 w h16 h23 h27) h30 h18 (dual_59 w h30 h29)

theorem solve_leaf_119 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_119 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9699378909837474 (by decide +kernel)
  have h30 := h 8534991987120030 (by decide +kernel)
  have h31 := h 9700409701927074 (by decide +kernel)
  exact region_143 w hm h10 h26 h19 h9 h30 h28 (dual_60 w h26 h15 h28 h23) h18 h31

theorem solve_leaf_120 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_120 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9699378909837474 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h31 := h 8599931641038750 (by decide +kernel)
  exact region_141 w hm h10 h26 h19 h9 h29 h31 h15 (dual_60 w h26 h15 h28 h23) h18

theorem solve_leaf_121 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_121 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h29 := h 8578285088442595 (by decide +kernel)
  have h30 := h 8051066916161633 (by decide +kernel)
  exact region_156 w hm h10 h26 h19 h9 h27 (dual_18 w h26 h17 h23) h29 h30 h17

theorem solve_leaf_122 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_122 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 8600962433128350 (by decide +kernel)
  have h31 := h 9677388761168034 (by decide +kernel)
  exact region_142 w hm h10 h26 h19 h9 h31 h28 (dual_18 w h26 h17 h23) h18 h17

theorem solve_leaf_123 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_123 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h30 := h 10249274426804191 (by decide +kernel)
  have h31 := h 8622952581797790 (by decide +kernel)
  exact region_145 w hm h10 h26 h19 h30 h31 h27 (dual_18 w h26 h17 h23) h18 h17

theorem solve_leaf_124 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_124 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 (dual_61 w h29 h26) h19 h29 h30 h27 (dual_62 w h29 h26 h17 h23) h18 h17

theorem solve_leaf_125 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_125 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_61 w h29 h26) h19 h9 h27 h30 h13 h18 h17

theorem solve_leaf_126 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_126 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9154568701216800 (by decide +kernel)
  have h28 := h 9721369058506914 (by decide +kernel)
  have h30 := h 9678075955894434 (by decide +kernel)
  exact region_151 w hm h10 h26 h21 h9 h22 h28 h20 h30 h27

theorem solve_leaf_127 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_127 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 8622265387071390 (by decide +kernel)
  exact region_150 w hm h10 h26 h21 h9 h29 h17 h20 h30 h15

theorem solve_leaf_128 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_128 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h29 h9 h30 h20 (dual_17 w h29 h26 h23) h15

theorem solve_leaf_129 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_129 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h28 := h 9721369058506914 (by decide +kernel)
  have h30 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h30 h20 (dual_63 w h16 h28 h23) h15

theorem solve_leaf_130 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_130 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9154568701216800 (by decide +kernel)
  have h29 := h 8578285088442595 (by decide +kernel)
  have h30 := h 8007086618822753 (by decide +kernel)
  exact region_157 w hm h10 h26 h21 h9 (dual_18 w h26 h17 h23) h29 h30 h17 h27

theorem solve_leaf_131 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_131 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9154568701216800 (by decide +kernel)
  have h28 := h 8578972284458910 (by decide +kernel)
  have h30 := h 10293254724143071 (by decide +kernel)
  exact region_146 w hm h10 h26 h21 h30 h28 (dual_18 w h26 h17 h23) h20 h17 h27

theorem solve_leaf_132 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_132 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600280607090275 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_153 w hm h2 (dual_61 w h29 h26) h21 h29 h30 (dual_62 w h29 h26 h17 h23) h20 h17 h27

theorem solve_leaf_133 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_133 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_155 w hm h2 (dual_61 w h29 h26) h21 h9 h30 h13 h20 h17 h27

theorem solve_leaf_134 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_134 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h29 := h 8577952144570275 (by decide +kernel)
  have h30 := h 7478172014495076 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 h30 (dual_64 w h23 h16 h29) h16 h13 h18

theorem solve_leaf_135 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_135 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h28 := h 8577952145860200 (by decide +kernel)
  have h29 := h 8577952144570275 (by decide +kernel)
  have h30 := h 10822169328470748 (by decide +kernel)
  exact region_73 w hm h12 h20 h11 h9 h29 h28 h13 h30 h18

theorem solve_leaf_136 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_136 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h28 := h 8577952145860200 (by decide +kernel)
  have h30 := h 8578628601919395 (by decide +kernel)
  exact region_120 w hm h12 h21 h9 h28 h13 h30 h11 (dual_65 w h28 h23) h19

theorem solve_leaf_137 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_137 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h27 := h 6906962806208679 (by decide +kernel)
  have h28 := h 8577952145860200 (by decide +kernel)
  have h29 := h 9722389198395549 (by decide +kernel)
  have h30 := h 9721712741046429 (by decide +kernel)
  exact region_84 w hm h12 (dual_66 w h27 h24) h30 h9 h28 h13 h29 (dual_65 w h28 h23) h27

theorem solve_leaf_138 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_138 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h28 := h 9722389197105624 (by decide +kernel)
  have h29 := h 8868628032264225 (by decide +kernel)
  exact region_86 w hm h12 (dual_67 w h24 h29) h11 h9 h25 h28 h22 h23 h29

theorem solve_leaf_139 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_139 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h28 := h 9722389197105624 (by decide +kernel)
  have h29 := h 9431713310701599 (by decide +kernel)
  have h30 := h 8587085393303523 (by decide +kernel)
  exact region_85 w hm h12 h24 h19 h9 h25 h28 h30 h29 h23

theorem solve_leaf_140 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_140 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h27 := h 6906962806208679 (by decide +kernel)
  have h28 := h 9722389197105624 (by decide +kernel)
  have h30 := h 9713255949662301 (by decide +kernel)
  exact region_68 w hm h12 h24 h19 h26 h30 h25 (dual_68 w h28 h27) h22 h23

theorem solve_leaf_141 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_141 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h27 := h 11393378536757145 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h30 := h 7434868174505956 (by decide +kernel)
  have h31 := h 6862982508869799 (by decide +kernel)
  exact region_81 w hm h12 h31 h19 h9 h27 (dual_69 w h30 h28) h13 h18 (dual_70 w h30 h23 h28)

theorem solve_leaf_142 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_142 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h30 := h 7434868174505956 (by decide +kernel)
  have h31 := h 11437358834096025 (by decide +kernel)
  exact region_176 w hm h12 h19 h30 h31 h24 (dual_69 w h30 h28) h13 h18 (dual_70 w h30 h23 h28)

theorem solve_leaf_143 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_143 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h30 := h 10865473168459868 (by decide +kernel)
  have h31 := h 8006410160183078 (by decide +kernel)
  exact region_183 w hm h12 h19 h9 h24 h31 h30 h29 h18 (dual_71 w h23 h28)

theorem solve_leaf_144 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_144 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h31 := h 10293931182782746 (by decide +kernel)
  exact region_181 w hm h12 h19 (dual_72 w h26 h24) h31 h24 h28 h29 h18 (dual_71 w h23 h28)

theorem solve_leaf_145 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_145 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 h29 h19 (dual_73 w h26 h29 h24) h30 h24 h28 h18 h17

theorem solve_leaf_146 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_146 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 h29 h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_147 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_147 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h27 := h 11393378536757145 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 6862982508869799 (by decide +kernel)
  exact region_81 w hm h12 h30 h19 h9 h27 h29 h13 h18 (dual_65 w h29 h23)

theorem solve_leaf_148 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_148 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h28 := h 8578628685805790 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 11437358834096025 (by decide +kernel)
  exact region_176 w hm h12 h19 (dual_74 w h29 h28) h30 h24 h29 h13 h18 (dual_65 w h29 h23)

theorem solve_leaf_149 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_149 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h28 := h 8578628685805790 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 10248941485511721 (by decide +kernel)
  have h31 := h 9699722508490594 (by decide +kernel)
  exact region_106 w hm h12 h28 h19 (dual_75 w h30 h26) h29 h31 h25 h18 h23

theorem solve_leaf_150 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_150 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 10248941485511721 (by decide +kernel)
  have h31 := h 8600618834475230 (by decide +kernel)
  exact region_79 w hm h12 h24 h19 h31 h30 h29 h25 h18 h23

theorem solve_leaf_151 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_151 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h30 := h 8051399857454103 (by decide +kernel)
  have h31 := h 10821160011134433 (by decide +kernel)
  exact region_66 w hm h12 h24 h19 h26 h30 h31 h25 h18 h23

theorem solve_leaf_152 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_152 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8600285974488675 (by decide +kernel)
  have h27 := h 11393378536757145 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h31 := h 7479181331831391 (by decide +kernel)
  exact region_68 w hm h12 h24 h19 h26 (dual_76 w h29 h27) h25 h31 h22 h23

theorem solve_leaf_153 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_153 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h31 := h 8577952145860200 (by decide +kernel)
  have h32 := h 6862982508869799 (by decide +kernel)
  exact region_81 w hm h12 h32 h19 h9 (dual_77 w h31 h26 h9) h31 h13 h18 (dual_65 w h31 h23)

theorem solve_leaf_154 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_154 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h30 := h 7434868174505956 (by decide +kernel)
  have h31 := h 8577952145860200 (by decide +kernel)
  have h32 := h 11437358834096025 (by decide +kernel)
  exact region_176 w hm h12 h19 h30 h32 h24 h31 h13 h18 (dual_65 w h31 h23)

theorem solve_leaf_155 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_155 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h28 := h 9150104099485601 (by decide +kernel)
  have h30 := h 7434868174505956 (by decide +kernel)
  have h31 := h 9722389197105624 (by decide +kernel)
  exact region_106 w hm h12 (dual_78 w h31 h30) h19 h28 h31 (dual_79 w h26 h28) h25 h18 h23

theorem solve_leaf_156 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_156 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h30 := h 10865473168459868 (by decide +kernel)
  have h31 := h 9721712657160034 (by decide +kernel)
  have h32 := h 8006410160183078 (by decide +kernel)
  exact region_183 w hm h12 h19 h9 h24 h32 h30 h29 h18 (dual_71 w h23 h31)

theorem solve_leaf_157 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_157 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h31 := h 9721712657160034 (by decide +kernel)
  have h32 := h 10293931182782746 (by decide +kernel)
  exact region_181 w hm h12 h19 h27 h32 h24 h31 h29 h18 (dual_71 w h23 h31)

theorem solve_leaf_158 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_158 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h28 := h 9150104099485601 (by decide +kernel)
  have h30 := h 10865473168459868 (by decide +kernel)
  have h31 := h 8578628685805790 (by decide +kernel)
  exact region_106 w hm h12 h31 h19 h28 (dual_80 w h30 h31) (dual_79 w h26 h28) h25 h18 h23

theorem solve_leaf_159 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_159 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 h29 h19 (dual_54 w h27 h29) h30 h24 (dual_81 w h29 h25) h18 h17

theorem solve_leaf_160 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_160 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 h29 h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_161 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_161 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9150237243480223 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  exact region_95 w hm h12 h27 h19 h28 (dual_82 w h9 h29 h27) h26 h25 h18 h23

theorem solve_leaf_162 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_162 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h28 := h 9150237243480223 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_83 w h9 h29 h28 h30) h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_163 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_163 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9150237243480223 (by decide +kernel)
  have h31 := h 9721390617145959 (by decide +kernel)
  exact region_95 w hm h12 h27 h19 h28 h31 h26 h25 h18 h23

theorem solve_leaf_164 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_164 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h30 := h 10271275314140196 (by decide +kernel)
  have h31 := h 8578950725819865 (by decide +kernel)
  exact region_89 w hm h12 h27 h19 h9 h31 h30 h25 h18 h23

theorem solve_leaf_165 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_165 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h30 := h 8029066028825628 (by decide +kernel)
  have h31 := h 8600285975778600 (by decide +kernel)
  exact region_91 w hm h12 h27 h19 h9 h26 h25 h30 h31 h23

theorem solve_leaf_166 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_166 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h26 := h 9700055368477149 (by decide +kernel)
  have h27 := h 8578295825819235 (by decide +kernel)
  have h31 := h 9700055367187224 (by decide +kernel)
  exact region_87 w hm h12 h27 h19 h9 (dual_84 w h26 h22) h31 h25 h18 h15

theorem solve_leaf_167 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_167 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 9722056253233314 (by decide +kernel)
  exact region_149 w hm h10 h27 h19 h9 h24 (dual_85 w h22 h24) (dual_57 w h30 h29) h18 h30

theorem solve_leaf_168 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_168 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 8578285089732510 (by decide +kernel)
  exact region_144 w hm h10 h27 h19 h9 h30 h15 (dual_86 w h30 h15 h22) h29 h18

theorem solve_leaf_169 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_169 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h30 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 h27 h19 h9 h24 (dual_85 w h22 h24) h30 h18 (dual_59 w h30 h29)

theorem solve_leaf_170 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_170 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9699378909837474 (by decide +kernel)
  have h30 := h 8534991987120030 (by decide +kernel)
  have h31 := h 9700409701927074 (by decide +kernel)
  exact region_143 w hm h10 h27 h19 h9 h30 h28 (dual_87 w h27 h25) h18 h31

theorem solve_leaf_171 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_171 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h31 := h 8599931641038750 (by decide +kernel)
  exact region_141 w hm h10 h27 h19 h9 h29 h31 h15 (dual_87 w h27 h25) h18

theorem solve_leaf_172 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_172 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 8578285088442595 (by decide +kernel)
  have h30 := h 8051066916161633 (by decide +kernel)
  exact region_156 w hm h10 h27 h19 h9 h24 (dual_87 w h27 h25) h29 h30 h17

theorem solve_leaf_173 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_173 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h28 := h 8600962433128350 (by decide +kernel)
  have h31 := h 9677388761168034 (by decide +kernel)
  exact region_142 w hm h10 h27 h19 h9 h31 h28 (dual_87 w h27 h25) h18 h17

theorem solve_leaf_174 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_174 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h30 := h 10249274426804191 (by decide +kernel)
  have h31 := h 8622952581797790 (by decide +kernel)
  exact region_145 w hm h10 h27 h19 h30 h31 h24 (dual_87 w h27 h25) h18 h17

theorem solve_leaf_175 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_175 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 (dual_61 w h29 h27) h19 h29 h30 h24 (dual_88 w h29 h27 h25) h18 h17

theorem solve_leaf_176 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_176 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h27 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_61 w h29 h27) h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_177 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_177 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9154499981744160 (by decide +kernel)
  have h29 := h 9722056253233314 (by decide +kernel)
  exact region_149 w hm h10 (dual_89 w h26 h25) h19 h9 h24 (dual_85 w h22 h24) (dual_57 w h29 h28) h18 h29

theorem solve_leaf_178 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_178 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9154499981744160 (by decide +kernel)
  have h29 := h 8578285089732510 (by decide +kernel)
  exact region_144 w hm h10 (dual_89 w h26 h25) h19 h9 h29 h15 (dual_86 w h29 h15 h22) h28 h18

theorem solve_leaf_179 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_179 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9145841361221664 (by decide +kernel)
  have h29 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 (dual_89 w h26 h25) h19 h9 h24 (dual_85 w h22 h24) h29 h18 (dual_59 w h29 h28)

theorem solve_leaf_180 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_180 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9699378909837474 (by decide +kernel)
  have h29 := h 8534991987120030 (by decide +kernel)
  have h30 := h 9700409701927074 (by decide +kernel)
  exact region_143 w hm h10 (dual_89 w h26 h25) h19 h9 h29 h27 h26 h18 h30

theorem solve_leaf_181 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_181 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9145841361221664 (by decide +kernel)
  have h30 := h 8599931641038750 (by decide +kernel)
  exact region_141 w hm h10 (dual_89 w h26 h25) h19 h9 h28 h30 h15 h26 h18

theorem solve_leaf_182 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_182 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 8578285088442595 (by decide +kernel)
  have h29 := h 8051066916161633 (by decide +kernel)
  exact region_156 w hm h10 (dual_89 w h26 h25) h19 h9 h24 h26 h28 h29 h17

theorem solve_leaf_183 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_183 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h27 := h 8600962433128350 (by decide +kernel)
  have h30 := h 9677388761168034 (by decide +kernel)
  exact region_142 w hm h10 (dual_89 w h26 h25) h19 h9 h30 h27 h26 h18 h17

theorem solve_leaf_184 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_184 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h29 := h 10249274426804191 (by decide +kernel)
  have h30 := h 8622952581797790 (by decide +kernel)
  exact region_145 w hm h10 (dual_89 w h26 h25) h19 h29 h30 h24 h26 h18 h17

theorem solve_leaf_185 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_185 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h29 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 (dual_90 w h28 h26 h25) h19 h28 h29 h24 (dual_91 w h28 h26) h18 h17

theorem solve_leaf_186 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_186 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h29 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_90 w h28 h26 h25) h19 h9 h24 h29 h13 h18 h17

theorem solve_leaf_187 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_187 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 (dual_92 w h29 h25) h19 (dual_93 w h26 h29) h30 h24 h29 h18 h17

theorem solve_leaf_188 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_188 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_92 w h29 h25) h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_189 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_189 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h27 := h 10821160011134433 (by decide +kernel)
  have h28 := h 8577597811120365 (by decide +kernel)
  have h30 := h 9699378909837474 (by decide +kernel)
  exact region_40 w hm h14 h26 h25 h19 h9 (dual_94 w h28 h27 h18) h30 h18 h15

theorem solve_leaf_190 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_190 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h27 := h 10821160011134433 (by decide +kernel)
  have h28 := h 8577597811120365 (by decide +kernel)
  have h30 := h 8600962433128350 (by decide +kernel)
  have h31 := h 8028389571475878 (by decide +kernel)
  exact region_42 w hm h14 h26 h25 h19 h9 (dual_95 w h27 h28) h31 h30 h17

theorem solve_leaf_191 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_191 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h28 := h 8577597811120365 (by decide +kernel)
  have h31 := h 10271951771489946 (by decide +kernel)
  exact region_41 w hm h14 h26 h25 h19 h9 h28 h31 h18 h17

theorem solve_leaf_192 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_192 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_152 w hm h2 (dual_92 w h29 h25) h19 (dual_93 w h26 h29) h30 h24 h29 h18 h17

theorem solve_leaf_193 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_193 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_154 w hm h2 (dual_92 w h29 h25) h19 h9 h24 h30 h13 h18 h17

theorem solve_leaf_194 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_194 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h28 := h 9722743531845459 (by decide +kernel)
  have h30 := h 9150101952010273 (by decide +kernel)
  have h31 := h 9699378911127399 (by decide +kernel)
  exact region_44 w hm h14 h26 h25 h19 h30 h28 h31 h18 h17

theorem solve_leaf_195 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_195 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h27 := h 10821160011134433 (by decide +kernel)
  have h30 := h 9150101952010273 (by decide +kernel)
  have h31 := h 8600962431838425 (by decide +kernel)
  exact region_30 w hm h14 h24 h25 h19 h31 (dual_96 w h31 h30) h27 h18 h17

theorem solve_leaf_196 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_196 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h29 := h 8578628685805790 (by decide +kernel)
  have h30 := h 9150239390955551 (by decide +kernel)
  have h31 := h 9699722508490594 (by decide +kernel)
  exact region_46 w hm h14 h29 h25 h19 h30 h13 h31 h18 h17

theorem solve_leaf_197 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_197 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h27 := h 10821160011134433 (by decide +kernel)
  have h30 := h 9150239390955551 (by decide +kernel)
  have h31 := h 8600618834475230 (by decide +kernel)
  have h32 := h 8050723400104353 (by decide +kernel)
  exact region_30 w hm h14 h24 h25 h19 (dual_97 w h31 h30) h32 h27 h18 h17

theorem solve_leaf_198 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_198 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h31 := h 8600618834475230 (by decide +kernel)
  have h32 := h 10249617942861471 (by decide +kernel)
  exact region_35 w hm h14 h24 h25 h19 h31 h32 h13 h18 h17

theorem solve_leaf_199 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_199 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h30 := h 9699378909837474 (by decide +kernel)
  exact region_40 w hm h14 h26 h25 h19 h9 (dual_98 w h29 h22) h30 h18 h15

theorem solve_leaf_200 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_200 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h27 := h 7479181331831391 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h30 := h 8600962433128350 (by decide +kernel)
  exact region_42 w hm h14 h26 h25 h19 h9 h29 (dual_99 w h27 h29) h30 h17

theorem solve_leaf_201 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_201 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h27 := h 7479181331831391 (by decide +kernel)
  have h29 := h 8600962431838425 (by decide +kernel)
  have h30 := h 9712985366722401 (by decide +kernel)
  exact region_32 w hm h14 h24 h25 h19 h29 h30 h27 h22 h17

theorem solve_leaf_202 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_202 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9431578019231649 (by decide +kernel)
  have h30 := h 8587355976243423 (by decide +kernel)
  exact region_38 w hm h14 h24 h25 h19 h9 h13 h30 h28 h17

theorem solve_leaf_203 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_203 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9145772641749024 (by decide +kernel)
  have h25 := h 9150238317217887 (by decide +kernel)
  have h28 := h 8868763323734175 (by decide +kernel)
  have h29 := h 9721374512371239 (by decide +kernel)
  exact region_39 w hm h14 (dual_100 w h28 h24) h25 h29 h9 h13 h22 h17 h28

theorem solve_leaf_204 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_204 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h29 := h 8578966830594585 (by decide +kernel)
  have h30 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 h29 h9 h13 (dual_101 w h29 h22) h30 h19

theorem solve_leaf_205 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_205 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h29 := h 8578966830594585 (by decide +kernel)
  have h30 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h30 h13 (dual_102 w h29 h17 h22) h19

theorem solve_leaf_206 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_206 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h28 := h 8577952144570275 (by decide +kernel)
  have h29 := h 7478172014495076 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 h29 (dual_64 w h23 h16 h28) h16 h13 h18

theorem solve_leaf_207 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_207 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h27 := h 6862982508869799 (by decide +kernel)
  have h28 := h 8577952144570275 (by decide +kernel)
  have h29 := h 10822169328470748 (by decide +kernel)
  exact region_73 w hm h12 h20 h11 h9 h28 (dual_103 w h25 h27) h13 h29 h18

theorem solve_leaf_208 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_208 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h27 := h 6862982508869799 (by decide +kernel)
  have h29 := h 8578628601919395 (by decide +kernel)
  exact region_120 w hm h12 h21 h9 (dual_103 w h25 h27) h13 h29 h11 (dual_104 w h25 h27 h23) h19

theorem solve_leaf_209 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_209 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h27 := h 6862982508869799 (by decide +kernel)
  have h28 := h 9722389198395549 (by decide +kernel)
  have h29 := h 9721712741046429 (by decide +kernel)
  exact region_84 w hm h12 h27 h29 h9 (dual_103 w h25 h27) h13 h28 (dual_104 w h25 h27 h23) (dual_105 w h27 h24)

theorem solve_leaf_210 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_210 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h27 := h 11437358834096025 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h30 := h 7434868174505956 (by decide +kernel)
  exact region_177 w hm h12 h21 h30 h27 (dual_69 w h30 h28) h13 h20 (dual_70 w h30 h23 h28) h24

theorem solve_leaf_211 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_211 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h30 := h 10865473168459868 (by decide +kernel)
  have h31 := h 8006410160183078 (by decide +kernel)
  exact region_184 w hm h12 h21 h9 h31 h30 h29 h20 (dual_71 w h23 h28) h24

theorem solve_leaf_212 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_212 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 8578290457130915 (by decide +kernel)
  have h31 := h 10293931182782746 (by decide +kernel)
  exact region_182 w hm h12 h21 h26 h31 h28 h29 h20 (dual_71 w h23 h28) h24

theorem solve_leaf_213 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_213 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9721712657160034 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_153 w hm h2 h29 h21 (dual_54 w h26 h29) h30 h28 h20 h17 h24

theorem solve_leaf_214 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_214 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9722050885834909 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_155 w hm h2 h29 h21 h9 h30 h13 h20 h17 h24

theorem solve_leaf_215 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_215 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h27 := h 11437358834096025 (by decide +kernel)
  have h28 := h 8578628685805790 (by decide +kernel)
  have h30 := h 8577952145860200 (by decide +kernel)
  exact region_177 w hm h12 h21 (dual_74 w h30 h28) h27 h30 h13 h20 (dual_65 w h30 h23) h24

theorem solve_leaf_216 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_216 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h28 := h 8578628685805790 (by decide +kernel)
  have h29 := h 9150103025747937 (by decide +kernel)
  have h30 := h 9722389197105624 (by decide +kernel)
  have h31 := h 10292921782850601 (by decide +kernel)
  exact region_175 w hm h12 h21 h28 h31 h30 h29 h20 h23 h24

theorem solve_leaf_217 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_217 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9150103025747937 (by decide +kernel)
  have h31 := h 8007419560115223 (by decide +kernel)
  exact region_171 w hm h12 h21 h26 h31 h25 h29 h20 h23 h24

theorem solve_leaf_218 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_218 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h26 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9150238317217887 (by decide +kernel)
  have h30 := h 8006743102765473 (by decide +kernel)
  exact region_133 w hm h14 h29 h21 (dual_106 w h26 h29) h30 h25 h20 h17 h24

theorem solve_leaf_219 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_219 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h28 := h 8578628685805790 (by decide +kernel)
  have h29 := h 9150238317217887 (by decide +kernel)
  have h30 := h 10293598240200351 (by decide +kernel)
  exact region_137 w hm h14 h29 h21 h28 h30 h13 h20 h17 h24

theorem solve_leaf_220 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_220 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9721369058506914 (by decide +kernel)
  have h29 := h 9678075955894434 (by decide +kernel)
  exact region_151 w hm h10 h26 h21 h9 h22 h27 h20 h29 h24

theorem solve_leaf_221 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_221 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9678075957184359 (by decide +kernel)
  have h29 := h 8622265387071390 (by decide +kernel)
  exact region_150 w hm h10 h26 h21 h9 h28 h17 h20 h29 h15

theorem solve_leaf_222 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_222 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h28 := h 8622265385781465 (by decide +kernel)
  have h29 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h28 h9 h29 h20 (dual_107 w h28 h25 h20) h15

theorem solve_leaf_223 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_223 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h27 := h 9721369058506914 (by decide +kernel)
  have h29 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h29 h20 (dual_108 w h25 h27 h20) h15

theorem solve_leaf_224 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_224 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 8578285088442595 (by decide +kernel)
  have h29 := h 9721369059796839 (by decide +kernel)
  have h30 := h 8007086618822753 (by decide +kernel)
  exact region_157 w hm h10 h26 h21 h9 h29 h28 h30 h17 h24

theorem solve_leaf_225 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_225 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h27 := h 8578972284458910 (by decide +kernel)
  have h29 := h 9721369059796839 (by decide +kernel)
  have h30 := h 10293254724143071 (by decide +kernel)
  exact region_146 w hm h10 h26 h21 h30 h27 h29 h20 h17 h24

theorem solve_leaf_226 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_226 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 8578285088442595 (by decide +kernel)
  have h29 := h 8578972283168985 (by decide +kernel)
  exact region_133 w hm h14 (dual_109 w h29 h26) h21 h29 (dual_110 w h29 h28) h25 h20 h17 h24

theorem solve_leaf_227 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_227 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h29 := h 9721712657160034 (by decide +kernel)
  have h30 := h 9150170688002080 (by decide +kernel)
  exact region_153 w hm h2 (dual_61 w h28 h26) h21 h28 h30 h29 h20 h17 h24

theorem solve_leaf_228 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_228 w) : Sparse w := by
  have h2 := h 9150170671487008 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h30 := h 9150170654963744 (by decide +kernel)
  exact region_155 w hm h2 (dual_61 w h28 h26) h21 h9 h30 h13 h20 h17 h24

theorem solve_leaf_229 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_229 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 10865140308473313 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h29 := h 8578628685805790 (by decide +kernel)
  have h30 := h 8006743102765473 (by decide +kernel)
  exact region_133 w hm h14 (dual_111 w h28 h26 h29) h21 (dual_112 w h28 h29) h30 h25 h20 h17 h24

theorem solve_leaf_230 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_230 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9722056254523229 (by decide +kernel)
  have h29 := h 8578628685805790 (by decide +kernel)
  have h30 := h 10293598240200351 (by decide +kernel)
  exact region_137 w hm h14 (dual_111 w h28 h26 h29) h21 h29 h30 h13 h20 h17 h24

theorem solve_leaf_231 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_231 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h28 := h 8577952144570275 (by decide +kernel)
  have h29 := h 7478172014495076 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 h29 (dual_64 w h23 h16 h28) h16 h13 h18

theorem solve_leaf_232 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_232 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h28 := h 8577952144570275 (by decide +kernel)
  have h29 := h 10822169328470748 (by decide +kernel)
  exact region_73 w hm h12 h20 h11 h9 h28 (dual_113 w h28 h22) h13 h29 h18

theorem solve_leaf_233 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_233 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 8578628601919395 (by decide +kernel)
  exact region_120 w hm h12 h21 h9 h29 h13 h30 h11 (dual_65 w h29 h23) h19

theorem solve_leaf_234 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_234 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 7435201034492511 (by decide +kernel)
  have h28 := h 9722389198395549 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 9721712741046429 (by decide +kernel)
  exact region_84 w hm h12 (dual_114 w h25 h29) h30 h9 h29 h13 h28 (dual_65 w h29 h23) (dual_115 w h25 h29 h24)

theorem solve_leaf_235 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_235 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h27 := h 9150103025747937 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 8864230002530337 (by decide +kernel)
  exact region_86 w hm h12 h30 h11 h9 h27 h29 h22 h23 (dual_116 w h24 h30)

theorem solve_leaf_236 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_236 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 8578289333835747 (by decide +kernel)
  have h27 := h 9150103025747937 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 9436111340435487 (by decide +kernel)
  exact region_180 w hm h12 h21 h9 h27 h29 h26 h30 h23 h24

theorem solve_leaf_237 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_237 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 8578289333835747 (by decide +kernel)
  have h27 := h 9150238317217887 (by decide +kernel)
  have h29 := h 9435976048965537 (by decide +kernel)
  exact region_140 w hm h14 h27 h21 h9 h13 (dual_117 w h26 h27) h29 h17 h24

theorem solve_leaf_238 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_238 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h27 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9721374512371239 (by decide +kernel)
  have h29 := h 8864365294000287 (by decide +kernel)
  exact region_39 w hm h14 h29 h27 h28 h9 h13 h22 h17 (dual_118 w h29 h24)

theorem solve_leaf_239 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_239 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h28 := h 8578966830594585 (by decide +kernel)
  have h29 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 h28 h9 h13 (dual_101 w h28 h22) h29 h19

theorem solve_leaf_240 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_240 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h28 := h 8578966830594585 (by decide +kernel)
  have h29 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h29 h13 (dual_102 w h28 h17 h22) h19

theorem solve_leaf_241 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_241 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 7435201034492511 (by decide +kernel)
  have h26 := h 9722052009130077 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h29 := h 8578295825819235 (by decide +kernel)
  exact region_173 w hm h12 h21 h29 h26 (dual_119 w h29 h27) h25 h22 h23 h24

theorem solve_leaf_242 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_242 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 7435201034492511 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h29 := h 9722045517146589 (by decide +kernel)
  have h30 := h 8007086618822753 (by decide +kernel)
  exact region_157 w hm h10 h29 h21 h9 h27 (dual_120 w h27 h25 h13) h30 h17 h24

theorem solve_leaf_243 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_243 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h28 := h 9678075955894434 (by decide +kernel)
  have h29 := h 9722045517146589 (by decide +kernel)
  have h31 := h 9721369058506914 (by decide +kernel)
  exact region_151 w hm h10 h29 h21 h9 h22 h31 h20 h28 h24

theorem solve_leaf_244 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_244 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h29 := h 9722045517146589 (by decide +kernel)
  have h30 := h 10293254724143071 (by decide +kernel)
  have h31 := h 8578972284458910 (by decide +kernel)
  exact region_146 w hm h10 h29 h21 h30 h31 h27 h20 h17 h24

theorem solve_leaf_245 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_245 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h28 := h 8622265387071390 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  exact region_150 w hm h10 (dual_121 w h23 h28 h16) h21 h9 h29 h17 h20 h28 h15

theorem solve_leaf_246 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_246 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h28 := h 8622265387071390 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h29 h9 h30 h20 h28 h15

theorem solve_leaf_247 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_247 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h30 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h30 h20 h27 h15

theorem solve_leaf_248 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_248 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h23 := h 9700060735875549 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 7435201034492511 (by decide +kernel)
  have h26 := h 9722052009130077 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9150103025747937 (by decide +kernel)
  exact region_173 w hm h12 h21 (dual_122 w h27 h29) h26 h29 h25 h22 h23 h24

theorem solve_leaf_249 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_249 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h25 := h 7435201034492511 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9150238317217887 (by decide +kernel)
  have h30 := h 9721781426190177 (by decide +kernel)
  exact region_135 w hm h14 h29 h21 h27 h30 h25 h22 h17 h24

theorem solve_leaf_250 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_250 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h28 := h 9435976048965537 (by decide +kernel)
  have h29 := h 9150238317217887 (by decide +kernel)
  have h30 := h 8578559916775647 (by decide +kernel)
  exact region_140 w hm h14 h29 h21 h9 h13 h30 h28 h17 h24

theorem solve_leaf_251 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_251 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h24 := h 9154568701216800 (by decide +kernel)
  have h26 := h 9722052009130077 (by decide +kernel)
  have h28 := h 8864365294000287 (by decide +kernel)
  have h29 := h 9721374512371239 (by decide +kernel)
  exact region_39 w hm h14 h28 (dual_123 w h26 h22 h28) h29 h9 h13 h22 h17 (dual_118 w h28 h24)

theorem solve_leaf_252 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_252 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h29 := h 8578966830594585 (by decide +kernel)
  have h30 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 h29 h9 h13 (dual_101 w h29 h22) h30 h19

theorem solve_leaf_253 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_253 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671740897 (by decide +kernel)
  have h29 := h 8578966830594585 (by decide +kernel)
  have h30 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h30 h13 (dual_102 w h29 h17 h22) h19

theorem solve_leaf_254 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_254 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 7478172014495076 (by decide +kernel)
  exact region_69 w hm h12 h20 h11 h9 h30 (dual_124 w h29 h16 h22) h16 h13 h18

theorem solve_leaf_255 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_255 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h29 := h 8577952145860200 (by decide +kernel)
  have h30 := h 10822169328470748 (by decide +kernel)
  exact region_73 w hm h12 h20 h11 h9 (dual_125 w h29 h22) h29 h13 h30 h18

theorem solve_leaf_256 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_256 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 8868628032522210 (by decide +kernel)
  exact region_74 w hm h12 (dual_126 w h30 h31) h11 h9 h22 h24 h29 h16 h31

theorem solve_leaf_257 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_257 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h28 := h 8587085393303523 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9431713310443614 (by decide +kernel)
  exact region_72 w hm h12 h30 h11 h9 h28 h31 h24 h18 h16

theorem solve_leaf_258 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_258 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h29 := h 9722389197105624 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 8864230002788322 (by decide +kernel)
  exact region_74 w hm h12 h31 h11 h9 h22 h24 h29 h16 (dual_127 w h30 h31)

theorem solve_leaf_259 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_259 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h27 := h 8578289333835747 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 9436111340177502 (by decide +kernel)
  exact region_174 w hm h12 h11 h9 h27 h31 h24 h20 h16 h30

theorem solve_leaf_260 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_260 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h27 := h 8578289333835747 (by decide +kernel)
  have h28 := h 9713255949662301 (by decide +kernel)
  have h29 := h 8868628032264225 (by decide +kernel)
  exact region_83 w hm h12 (dual_128 w h28 h27) h11 h26 h28 h29 h24 h18 h16

theorem solve_leaf_261 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_261 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h27 := h 8578289333835747 (by decide +kernel)
  have h28 := h 9713255949662301 (by decide +kernel)
  have h29 := h 9431713310701599 (by decide +kernel)
  have h30 := h 8868628032006240 (by decide +kernel)
  exact region_82 w hm h12 (dual_128 w h28 h27) h19 (dual_129 w h26 h29) h30 h29 h24 h18 h16

theorem solve_leaf_262 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_262 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h27 := h 8578289333835747 (by decide +kernel)
  have h28 := h 9713255949662301 (by decide +kernel)
  have h30 := h 9431713310959584 (by decide +kernel)
  exact region_67 w hm h12 (dual_128 w h28 h27) h19 (dual_130 w h9 h26) h30 h22 h24 h18 h16

theorem solve_leaf_263 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_263 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h27 := h 9722052009130077 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8868628032264225 (by decide +kernel)
  exact region_83 w hm h12 h28 h11 h26 (dual_131 w h27 h28) h30 h24 h18 h16

theorem solve_leaf_264 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_264 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9431713310701599 (by decide +kernel)
  have h31 := h 8868628032006240 (by decide +kernel)
  exact region_82 w hm h12 h28 h19 (dual_129 w h26 h30) h31 h30 h24 h18 h16

theorem solve_leaf_265 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_265 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 8028400308852518 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9431713310959584 (by decide +kernel)
  exact region_67 w hm h12 h28 h19 (dual_130 w h9 h26) h31 h22 h24 h18 h16

theorem solve_leaf_266 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_266 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  exact region_188 w hm h3 h29 (dual_132 w h29 h25) h11 h20 h30 (dual_133 w h29 h24) h16 h18

theorem solve_leaf_267 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_267 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  exact region_189 w hm h3 h29 (dual_132 w h29 h25) h11 h21 (dual_133 w h29 h24) h30 h16 h19

theorem solve_leaf_268 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_268 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h27 := h 9722052009130077 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h31 := h 8864230002530337 (by decide +kernel)
  have h32 := h 8006410160183078 (by decide +kernel)
  exact region_179 w hm h12 h11 h32 h27 h31 h24 h20 h16 h28

theorem solve_leaf_269 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_269 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 8578290458421155 (by decide +kernel)
  have h31 := h 8864230002530337 (by decide +kernel)
  have h32 := h 10293931182782746 (by decide +kernel)
  exact region_185 w hm h12 h29 h25 h32 (dual_134 w h32 h31) h24 h20 h16 h28

theorem solve_leaf_270 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_270 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8864230002272352 (by decide +kernel)
  have h31 := h 9436111340435487 (by decide +kernel)
  have h32 := h 9436113504945953 (by decide +kernel)
  exact region_178 w hm h12 h21 h32 h30 h31 h24 h20 h16 h28

theorem solve_leaf_271 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_271 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 8578290458421155 (by decide +kernel)
  have h31 := h 9436111340435487 (by decide +kernel)
  have h32 := h 8864227838019871 (by decide +kernel)
  exact region_185 w hm h12 h29 h25 (dual_135 w h32 h31) h32 h24 h20 h16 h28

theorem solve_leaf_272 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_272 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 9436111340693472 (by decide +kernel)
  exact region_172 w hm h12 h21 h25 h30 h22 h24 h20 h16 h28

theorem solve_leaf_273 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_273 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  exact region_188 w hm h3 h29 (dual_132 w h29 h25) h11 h20 h30 (dual_133 w h29 h24) h16 h18

theorem solve_leaf_274 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_274 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  exact region_189 w hm h3 h29 (dual_132 w h29 h25) h11 h21 (dual_133 w h29 h24) h30 h16 h19

theorem solve_leaf_275 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_275 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 9436113504945953 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8868628032006240 (by decide +kernel)
  exact region_82 w hm h12 h29 h19 h27 h30 (dual_136 w h26 h27) h24 h18 h16

theorem solve_leaf_276 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_276 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h28 := h 8600285974488675 (by decide +kernel)
  have h29 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9431713310959584 (by decide +kernel)
  exact region_67 w hm h12 h29 h19 h28 h30 h22 h24 h18 h16

theorem solve_leaf_277 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_277 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 9436113504945953 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8864230002272352 (by decide +kernel)
  exact region_178 w hm h12 h21 h27 h30 (dual_137 w h26 h27 h29) h24 h20 h16 h29

theorem solve_leaf_278 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_278 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9154568701216800 (by decide +kernel)
  have h30 := h 9436111340693472 (by decide +kernel)
  exact region_172 w hm h12 h21 h25 h30 h22 h24 h20 h16 h29

theorem solve_leaf_279 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_279 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h28 := h 9700055368477149 (by decide +kernel)
  have h29 := h 9700055369767074 (by decide +kernel)
  exact region_87 w hm h12 h25 h19 h9 h29 (dual_138 w h28 h22) h24 h18 h15

theorem solve_leaf_280 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_280 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h27 := h 9436113504945953 (by decide +kernel)
  have h28 := h 9700055368477149 (by decide +kernel)
  have h30 := h 8050401276204513 (by decide +kernel)
  exact region_97 w hm h12 h25 h19 (dual_139 w h28 h27) h30 h28 h24 h18 h16

theorem solve_leaf_281 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_281 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 8600285973198750 (by decide +kernel)
  have h30 := h 10249940066761311 (by decide +kernel)
  exact region_92 w hm h12 h25 h19 h9 h30 h29 h24 h18 h16

theorem solve_leaf_282 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_282 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 8864227838019871 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9150169598003296 (by decide +kernel)
  have h32 := h 8600285974488675 (by decide +kernel)
  exact region_110 w hm h12 h30 (dual_140 w h32 h31) h32 h26 h27 h24 h18 h16

theorem solve_leaf_283 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_283 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h28 := h 8314343141025634 (by decide +kernel)
  have h31 := h 9150169598003296 (by decide +kernel)
  have h32 := h 9700055368477149 (by decide +kernel)
  exact region_111 w hm h12 h25 h31 h9 h32 h28 h24 h18 h16

theorem solve_leaf_284 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_284 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 8864227838019871 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9150171744962528 (by decide +kernel)
  have h32 := h 8600280607090595 (by decide +kernel)
  exact region_110 w hm h12 h30 h32 (dual_141 w h32 h31) h26 h27 h24 h18 h16

theorem solve_leaf_285 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_285 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h29 := h 8578290458421155 (by decide +kernel)
  have h31 := h 9150171744962528 (by decide +kernel)
  have h32 := h 9700060735875229 (by decide +kernel)
  exact region_127 w hm h12 h29 h31 h11 h32 h19 h24 h18 h16

theorem solve_leaf_286 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_286 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 8864227838019871 (by decide +kernel)
  have h29 := h 8578290458421155 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  exact region_185 w hm h12 h29 h25 (dual_142 w h26 h30) h27 h24 h20 h16 h30

theorem solve_leaf_287 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_287 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  exact region_188 w hm h3 h29 (dual_132 w h29 h25) h11 h20 h30 (dual_133 w h29 h24) h16 h18

theorem solve_leaf_288 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_288 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 9722050884544669 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  exact region_189 w hm h3 h29 (dual_132 w h29 h25) h11 h21 (dual_133 w h29 h24) h30 h16 h19

theorem solve_leaf_289 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_289 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h26 := h 10271941034113306 (by decide +kernel)
  have h27 := h 8864227838019871 (by decide +kernel)
  have h29 := h 9700055369767074 (by decide +kernel)
  exact region_87 w hm h12 h25 h19 h9 h29 (dual_143 w h26 h27) h24 h18 h15

theorem solve_leaf_290 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_290 w) : Sparse w := by
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h27 := h 8864227838019871 (by decide +kernel)
  have h28 := h 9985998201940190 (by decide +kernel)
  have h30 := h 8050401276204513 (by decide +kernel)
  exact region_97 w hm h12 h25 h19 h28 h30 (dual_144 w h28 h27) h24 h18 h16

theorem solve_leaf_291 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_291 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h12 := h 9722050885855389 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 8578295825819235 (by decide +kernel)
  have h29 := h 8600285973198750 (by decide +kernel)
  have h30 := h 10249940066761311 (by decide +kernel)
  exact region_92 w hm h12 h25 h19 h9 h30 h29 h24 h18 h16

theorem solve_leaf_292 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_292 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 9722056253233314 (by decide +kernel)
  exact region_149 w hm h10 h25 h19 h9 (dual_145 w h22 h28) h28 (dual_57 w h30 h29) h18 h30

theorem solve_leaf_293 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_293 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 8578285089732510 (by decide +kernel)
  exact region_144 w hm h10 h25 h19 h9 h30 h15 h27 h29 h18

theorem solve_leaf_294 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_294 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h30 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 h25 h19 h9 (dual_145 w h22 h28) h28 h30 h18 (dual_59 w h30 h29)

theorem solve_leaf_295 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_295 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h30 := h 8534991987120030 (by decide +kernel)
  have h31 := h 9700409701927074 (by decide +kernel)
  exact region_143 w hm h10 h25 h19 h9 h30 (dual_146 w h25 h28 h22 h24) (dual_87 w h25 h24) h18 h31

theorem solve_leaf_296 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_296 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h31 := h 8599931641038750 (by decide +kernel)
  exact region_141 w hm h10 h25 h19 h9 h29 h31 h15 (dual_87 w h25 h24) h18

theorem solve_leaf_297 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_297 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h28 := h 9158966730692703 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9414123356276513 (by decide +kernel)
  exact region_147 w hm h10 h25 h19 h31 h28 h30 (dual_87 w h25 h24) h18 h27

theorem solve_leaf_298 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_298 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 8578628687095715 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 8886217986689311 (by decide +kernel)
  exact region_160 w hm h10 h25 (dual_147 w h9 h26 h27) h9 (dual_148 w h31 h30) (dual_87 w h25 h24) h29 h27 h31

theorem solve_leaf_299 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_299 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 9436113504945953 (by decide +kernel)
  exact region_148 w hm h10 h25 h21 h31 h22 (dual_87 w h25 h24) h20 h27 h30

theorem solve_leaf_300 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_300 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 8578628687095715 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 8864227838019871 (by decide +kernel)
  exact region_160 w hm h10 h25 (dual_147 w h9 h26 h27) h9 h31 (dual_87 w h25 h24) h29 h27 (dual_149 w h31 h30)

theorem solve_leaf_301 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_301 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 9721712655870109 (by decide +kernel)
  exact region_159 w hm h10 h25 (dual_147 w h9 h26 h27) h9 h20 h29 (dual_87 w h25 h24) h27 h18

theorem solve_leaf_302 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_302 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h28 := h 9678075955894434 (by decide +kernel)
  have h29 := h 9722056253233314 (by decide +kernel)
  have h30 := h 6907295751370914 (by decide +kernel)
  exact region_131 w hm h10 h16 h26 h27 h9 h28 (dual_150 w h27 h23) h30 h29

theorem solve_leaf_303 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_303 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h30 := h 11393045591594910 (by decide +kernel)
  exact region_130 w hm h10 h16 h26 h27 h9 h20 h30 (dual_150 w h27 h23) h18

theorem solve_leaf_304 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_304 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h29 := h 8578285089732510 (by decide +kernel)
  exact region_128 w hm h10 h16 h19 h27 h9 h29 h15 (dual_150 w h27 h23) h18

theorem solve_leaf_305 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_305 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h28 := h 8622265387071390 (by decide +kernel)
  have h29 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h27 h9 h29 h20 h28 h15

theorem solve_leaf_306 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_306 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h29 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h29 h20 (dual_150 w h27 h23) h15

theorem solve_leaf_307 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_307 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 h25 h19 h9 (dual_145 w h22 h28) h28 h29 h18 (dual_151 w h26 h19)

theorem solve_leaf_308 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_308 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 8534991987120030 (by decide +kernel)
  exact region_143 w hm h10 h25 h19 h9 h29 (dual_146 w h25 h28 h22 h24) (dual_87 w h25 h24) h18 (dual_152 w h29 h26 h19)

theorem solve_leaf_309 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_309 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9158966730692703 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h31 := h 9145772641749024 (by decide +kernel)
  have h32 := h 9414123356276513 (by decide +kernel)
  exact region_147 w hm h10 h25 h19 h32 h28 h31 (dual_87 w h25 h24) h18 h29

theorem solve_leaf_310 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_310 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 8578628687095715 (by decide +kernel)
  have h31 := h 9145772641749024 (by decide +kernel)
  have h32 := h 8886217986689311 (by decide +kernel)
  exact region_160 w hm h10 h25 h27 h9 (dual_148 w h32 h31) (dual_87 w h25 h24) h30 h29 h32

theorem solve_leaf_311 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_311 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h31 := h 9154568701216800 (by decide +kernel)
  have h32 := h 9436113504945953 (by decide +kernel)
  exact region_148 w hm h10 h25 h21 h32 h22 (dual_87 w h25 h24) h20 h29 h31

theorem solve_leaf_312 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_312 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 8578628687095715 (by decide +kernel)
  have h31 := h 9154568701216800 (by decide +kernel)
  have h32 := h 8864227838019871 (by decide +kernel)
  exact region_160 w hm h10 h25 h27 h9 h32 (dual_87 w h25 h24) h30 h29 (dual_149 w h32 h31)

theorem solve_leaf_313 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_313 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 9721712655870109 (by decide +kernel)
  exact region_159 w hm h10 h25 h27 h9 h20 h30 (dual_87 w h25 h24) h29 h18

theorem solve_leaf_314 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_314 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  exact region_167 w hm h10 h16 h29 (dual_153 w h29 h27) h26 h20 h30 (dual_150 w h29 h23) h18

theorem solve_leaf_315 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_315 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  exact region_168 w hm h10 h16 h29 (dual_153 w h29 h27) h26 h21 (dual_150 w h29 h23) h30 h19

theorem solve_leaf_316 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_316 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 8578285091023075 (by decide +kernel)
  have h30 := h 10821836383307873 (by decide +kernel)
  exact region_169 w hm h10 h29 h27 h9 h20 h28 (dual_87 w h25 h24) h30 h18

theorem solve_leaf_317 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_317 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h30 := h 7478504959657951 (by decide +kernel)
  exact region_167 w hm h10 h16 (dual_154 w h30 h27) h30 h26 h20 h28 (dual_155 w h30 h27 h23) h18

theorem solve_leaf_318 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_318 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 h29 h30 h9 h20 h28 (dual_156 w h29 h25 h24) h16 h18

theorem solve_leaf_319 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_319 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 h27 h30 h11 h20 h28 (dual_156 w h29 h25 h24) h16 h18

theorem solve_leaf_320 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_320 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 8578285091023075 (by decide +kernel)
  have h30 := h 10821836383307873 (by decide +kernel)
  exact region_170 w hm h10 h29 h27 h9 h21 (dual_87 w h25 h24) h28 h30 h19

theorem solve_leaf_321 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_321 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h30 := h 7478504959657951 (by decide +kernel)
  exact region_168 w hm h10 h16 (dual_154 w h30 h27) h30 h26 h21 (dual_155 w h30 h27 h23) h28 h19

theorem solve_leaf_322 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_322 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_187 w hm h3 h29 h30 h9 h21 (dual_156 w h29 h25 h24) h28 h16 h19

theorem solve_leaf_323 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_323 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025747937 (by decide +kernel)
  have h25 := h 9722045517146589 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_189 w hm h3 h27 h30 h11 h21 (dual_156 w h29 h25 h24) h28 h16 h19

theorem solve_leaf_324 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_324 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 9722056253233314 (by decide +kernel)
  exact region_149 w hm h10 (dual_157 w h16 h24 h29) h19 h9 (dual_145 w h22 h28) h28 (dual_57 w h30 h29) h18 h30

theorem solve_leaf_325 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_325 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 9154499981744160 (by decide +kernel)
  have h30 := h 8578285089732510 (by decide +kernel)
  exact region_144 w hm h10 (dual_157 w h16 h24 h29) h19 h9 h30 h15 h27 h29 h18

theorem solve_leaf_326 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_326 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h30 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 (dual_89 w h25 h24) h19 h9 (dual_145 w h22 h28) h28 h30 h18 (dual_59 w h30 h29)

theorem solve_leaf_327 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_327 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h30 := h 8534991987120030 (by decide +kernel)
  have h31 := h 9700409701927074 (by decide +kernel)
  exact region_143 w hm h10 (dual_89 w h25 h24) h19 h9 h30 (dual_158 w h30 h25 h22) h25 h18 h31

theorem solve_leaf_328 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_328 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h29 := h 9145841361221664 (by decide +kernel)
  have h31 := h 8599931641038750 (by decide +kernel)
  exact region_141 w hm h10 (dual_89 w h25 h24) h19 h9 h29 h31 h15 h25 h18

theorem solve_leaf_329 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_329 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h28 := h 9158966730692703 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9414123356276513 (by decide +kernel)
  exact region_147 w hm h10 (dual_89 w h25 h24) h19 h31 h28 h30 h25 h18 h27

theorem solve_leaf_330 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_330 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 8578628687095715 (by decide +kernel)
  have h30 := h 9145772641749024 (by decide +kernel)
  have h31 := h 8886217986689311 (by decide +kernel)
  exact region_160 w hm h10 (dual_89 w h25 h24) (dual_147 w h9 h26 h27) h9 (dual_148 w h31 h30) h25 h29 h27 h31

theorem solve_leaf_331 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_331 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 9436113504945953 (by decide +kernel)
  exact region_148 w hm h10 (dual_89 w h25 h24) h21 h31 h22 h25 h20 h27 h30

theorem solve_leaf_332 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_332 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 8578628687095715 (by decide +kernel)
  have h30 := h 9154568701216800 (by decide +kernel)
  have h31 := h 8864227838019871 (by decide +kernel)
  exact region_160 w hm h10 (dual_89 w h25 h24) (dual_147 w h9 h26 h27) h9 h31 h25 h29 h27 (dual_149 w h31 h30)

theorem solve_leaf_333 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_333 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 9678075957184359 (by decide +kernel)
  have h29 := h 9721712655870109 (by decide +kernel)
  exact region_159 w hm h10 (dual_89 w h25 h24) (dual_147 w h9 h26 h27) h9 h20 h29 h25 h27 h18

theorem solve_leaf_334 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_334 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h28 := h 9678075955894434 (by decide +kernel)
  have h29 := h 9722056253233314 (by decide +kernel)
  have h30 := h 6907295751370914 (by decide +kernel)
  exact region_131 w hm h10 h16 h26 h27 h9 h28 h25 h30 h29

theorem solve_leaf_335 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_335 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 6906619294021794 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h30 := h 11393045591594910 (by decide +kernel)
  exact region_130 w hm h10 h16 h26 h27 h9 h20 h30 h25 h18

theorem solve_leaf_336 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_336 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h29 := h 8578285089732510 (by decide +kernel)
  exact region_128 w hm h10 h16 h19 h27 h9 h29 h15 h25 h18

theorem solve_leaf_337 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_337 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8622265385781465 (by decide +kernel)
  have h28 := h 8622265387071390 (by decide +kernel)
  have h29 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 h27 h9 h29 h20 h28 h15

theorem solve_leaf_338 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_338 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h29 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h29 h20 h25 h15

theorem solve_leaf_339 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_339 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h28 := h 9141374612273121 (by decide +kernel)
  have h29 := h 9765349355845794 (by decide +kernel)
  exact region_149 w hm h10 (dual_89 w h25 h24) h19 h9 (dual_145 w h22 h28) h28 h29 h18 (dual_151 w h26 h19)

theorem solve_leaf_340 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_340 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h29 := h 8534991987120030 (by decide +kernel)
  exact region_143 w hm h10 (dual_89 w h25 h24) h19 h9 h29 (dual_158 w h29 h25 h22) h25 h18 (dual_152 w h29 h26 h19)

theorem solve_leaf_341 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_341 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9158966730692703 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h31 := h 9145772641749024 (by decide +kernel)
  have h32 := h 9414123356276513 (by decide +kernel)
  exact region_147 w hm h10 (dual_89 w h25 h24) h19 h32 h28 h31 h25 h18 h29

theorem solve_leaf_342 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_342 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 8578628687095715 (by decide +kernel)
  have h31 := h 9145772641749024 (by decide +kernel)
  have h32 := h 8886217986689311 (by decide +kernel)
  exact region_160 w hm h10 (dual_89 w h25 h24) h27 h9 (dual_148 w h32 h31) h25 h30 h29 h32

theorem solve_leaf_343 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_343 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h31 := h 9154568701216800 (by decide +kernel)
  have h32 := h 9436113504945953 (by decide +kernel)
  exact region_148 w hm h10 (dual_89 w h25 h24) h21 h32 h22 h25 h20 h29 h31

theorem solve_leaf_344 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_344 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 8578628687095715 (by decide +kernel)
  have h31 := h 9154568701216800 (by decide +kernel)
  have h32 := h 8864227838019871 (by decide +kernel)
  exact region_160 w hm h10 (dual_89 w h25 h24) h27 h9 h32 h25 h30 h29 (dual_149 w h32 h31)

theorem solve_leaf_345 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_345 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 9678075957184359 (by decide +kernel)
  have h30 := h 9721712655870109 (by decide +kernel)
  exact region_159 w hm h10 (dual_89 w h25 h24) h27 h9 h20 h30 h25 h29 h18

theorem solve_leaf_346 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_346 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 9150103025748000 (by decide +kernel)
  exact region_167 w hm h10 h16 h29 (dual_153 w h29 h27) h26 h20 h30 h25 h18

theorem solve_leaf_347 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_347 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 8578290458421155 (by decide +kernel)
  have h29 := h 8622265385781465 (by decide +kernel)
  have h30 := h 9150238317217824 (by decide +kernel)
  exact region_168 w hm h10 h16 h29 (dual_153 w h29 h27) h26 h21 h25 h30 h19

theorem solve_leaf_348 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_348 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 8578285091023075 (by decide +kernel)
  have h30 := h 10821836383307873 (by decide +kernel)
  exact region_169 w hm h10 h29 h27 h9 h20 h28 h25 h30 h18

theorem solve_leaf_349 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_349 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h30 := h 7478504959657951 (by decide +kernel)
  exact region_167 w hm h10 h16 (dual_154 w h30 h27) h30 h26 h20 h28 h25 h18

theorem solve_leaf_350 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_350 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 h29 h30 h9 h20 h28 (dual_159 w h29 h25) h16 h18

theorem solve_leaf_351 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_351 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 h27 h30 h11 h20 h28 (dual_159 w h29 h25) h16 h18

theorem solve_leaf_352 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_352 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 8578285091023075 (by decide +kernel)
  have h30 := h 10821836383307873 (by decide +kernel)
  exact region_170 w hm h10 h29 h27 h9 h21 h25 h28 h30 h19

theorem solve_leaf_353 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_353 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h26 := h 11393722048944030 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h30 := h 7478504959657951 (by decide +kernel)
  exact region_168 w hm h10 h16 (dual_154 w h30 h27) h30 h26 h21 h25 h28 h19

theorem solve_leaf_354 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_354 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_187 w hm h3 h29 h30 h9 h21 (dual_159 w h29 h25) h28 h16 h19

theorem solve_leaf_355 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_355 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 9721369059796839 (by decide +kernel)
  have h27 := h 9722050884544669 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_189 w hm h3 h27 h30 h11 h21 (dual_159 w h29 h25) h28 h16 h19

theorem solve_leaf_356 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_356 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h31 := h 9699378912417324 (by decide +kernel)
  exact region_40 w hm h14 h25 h24 h19 h9 h31 (dual_160 w h29 h22) h18 h15

theorem solve_leaf_357 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_357 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h31 := h 8600962430548500 (by decide +kernel)
  have h32 := h 10248587152061811 (by decide +kernel)
  exact region_43 w hm h14 h25 h24 h19 h9 h32 h31 h18 h23

theorem solve_leaf_358 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_358 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h30 := h 9985321744590440 (by decide +kernel)
  have h32 := h 8051754190904013 (by decide +kernel)
  exact region_45 w hm h14 h25 h24 h19 h30 h32 h29 h18 h23

theorem solve_leaf_359 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_359 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h30 := h 8315019598375384 (by decide +kernel)
  have h31 := h 9150034306533346 (by decide +kernel)
  exact region_48 w hm h14 h25 h24 h31 h9 h29 h30 h18 h23

theorem solve_leaf_360 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_360 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h29 := h 9699378911127399 (by decide +kernel)
  have h31 := h 9150307036432478 (by decide +kernel)
  exact region_63 w hm h14 h26 h24 h31 h27 (dual_161 w h29 h31) h19 h18 h23

theorem solve_leaf_361 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_361 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h29 := h 8600962431838425 (by decide +kernel)
  have h33 := h 9431578019489634 (by decide +kernel)
  exact region_31 w hm h14 h28 h24 h19 h29 h33 h22 h18 h23

theorem solve_leaf_362 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_362 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h31 := h 9436113504945953 (by decide +kernel)
  have h32 := h 9431578019231649 (by decide +kernel)
  have h33 := h 8868763323476190 (by decide +kernel)
  exact region_36 w hm h14 h28 h24 h19 h31 h33 h32 h18 h23

theorem solve_leaf_363 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_363 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9712985366722401 (by decide +kernel)
  have h31 := h 9436113504945953 (by decide +kernel)
  have h32 := h 8868763323734175 (by decide +kernel)
  exact region_37 w hm h14 h28 h24 h27 (dual_162 w h31 h32) h30 h32 h18 h23

theorem solve_leaf_364 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_364 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h29 := h 8600962431838425 (by decide +kernel)
  have h31 := h 8864227838019871 (by decide +kernel)
  have h32 := h 8600280607090595 (by decide +kernel)
  have h33 := h 10271264576763556 (by decide +kernel)
  exact region_47 w hm h14 h28 h24 h32 h29 h33 h31 h18 h23

theorem solve_leaf_365 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_365 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 9712985366722401 (by decide +kernel)
  have h31 := h 8864227838019871 (by decide +kernel)
  have h33 := h 8029076766202268 (by decide +kernel)
  exact region_37 w hm h14 h28 h24 h27 h33 h30 (dual_163 w h33 h31) h18 h23

theorem solve_leaf_366 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_366 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h29 := h 8600962431838425 (by decide +kernel)
  have h32 := h 9700060735875229 (by decide +kernel)
  exact region_63 w hm h14 h26 h24 (dual_164 w h29 h32) h27 h32 h19 h18 h23

theorem solve_leaf_367 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_367 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h31 := h 8868763323992160 (by decide +kernel)
  exact region_34 w hm h14 (dual_165 w h28 h31) h24 h27 h9 h22 h13 h23 h31

theorem solve_leaf_368 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_368 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9145772641749024 (by decide +kernel)
  have h30 := h 8587355976243423 (by decide +kernel)
  have h31 := h 9431578018973664 (by decide +kernel)
  exact region_33 w hm h14 h28 h24 h27 h9 h30 h31 h18 h23

theorem solve_leaf_369 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_369 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 9435976049223522 (by decide +kernel)
  exact region_134 w hm h14 h24 h21 h25 h30 h22 h20 h23 h28

theorem solve_leaf_370 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_370 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8864365293742302 (by decide +kernel)
  have h31 := h 9435976048965537 (by decide +kernel)
  have h32 := h 9436113504945953 (by decide +kernel)
  exact region_138 w hm h14 h24 h21 h32 h30 h31 h20 h23 h28

theorem solve_leaf_371 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_371 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h31 := h 9435976048965537 (by decide +kernel)
  have h32 := h 8864227838019871 (by decide +kernel)
  exact region_158 w hm h14 h24 h26 h25 (dual_166 w h32 h31) h32 h20 h23 h28

theorem solve_leaf_372 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_372 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h31 := h 8864365294000287 (by decide +kernel)
  have h32 := h 10293254725432996 (by decide +kernel)
  exact region_158 w hm h14 h24 h26 h25 h32 (dual_167 w h32 h31) h20 h23 h28

theorem solve_leaf_373 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_373 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 9721781426190177 (by decide +kernel)
  have h31 := h 8864365294000287 (by decide +kernel)
  have h32 := h 8007086617532828 (by decide +kernel)
  exact region_139 w hm h14 h24 h27 h32 h29 h31 h20 h23 h28

theorem solve_leaf_374 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_374 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h22 := h 9150170671224927 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h30 := h 8864365294258272 (by decide +kernel)
  exact region_34 w hm h14 h30 h24 h27 h9 h22 h13 h23 (dual_168 w h28 h30)

theorem solve_leaf_375 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_375 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h24 := h 9150238317217887 (by decide +kernel)
  have h27 := h 9721374512371239 (by decide +kernel)
  have h28 := h 9154568701216800 (by decide +kernel)
  have h29 := h 8578559916775647 (by decide +kernel)
  have h30 := h 9435976048707552 (by decide +kernel)
  exact region_136 w hm h14 h24 h27 h9 h29 h30 h20 h23 h28

theorem solve_leaf_376 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_376 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722050968430434 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h30 h11 h27 h9 h29 h28 (dual_169 w h27 h23) h18

theorem solve_leaf_377 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_377 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h28 := h 9150103025748000 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 h27 (dual_170 w h27 h26) h30 h20 h28 (dual_169 w h27 h23) h18

theorem solve_leaf_378 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_378 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h29 := h 8578290374535390 (by decide +kernel)
  exact region_54 w hm h14 h20 h11 h27 h9 h29 h13 (dual_169 w h27 h23) h18

theorem solve_leaf_379 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_379 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9721374511081314 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_57 w hm h14 h30 h11 h27 h9 h29 h28 (dual_169 w h27 h23) h19

theorem solve_leaf_380 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_380 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 8578290458421155 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h28 := h 9150238317217824 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_164 w hm h14 h11 h27 (dual_170 w h27 h26) h30 h21 h28 (dual_169 w h27 h23) h19

theorem solve_leaf_381 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_381 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8578966830594585 (by decide +kernel)
  have h29 := h 8578966831884510 (by decide +kernel)
  have h30 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 h27 h9 h13 h29 h30 h19

theorem solve_leaf_382 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_382 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h29 := h 8578966831884510 (by decide +kernel)
  have h30 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h30 h13 (dual_171 w h29 h17 h23) h19

theorem solve_leaf_383 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_383 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 (dual_172 w h25 h29) h30 h9 h20 h27 h29 h16 h18

theorem solve_leaf_384 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_384 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 h26 h30 h11 h20 h27 h29 h16 h18

theorem solve_leaf_385 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_385 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 10293249272858596 (by decide +kernel)
  exact region_161 w hm h14 h29 h25 h30 h9 h20 h27 (dual_173 w h26 h23) h18

theorem solve_leaf_386 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_386 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 10865134938494753 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 8007092070107228 (by decide +kernel)
  exact region_165 w hm h14 h29 h26 h30 h28 h20 h27 (dual_173 w h26 h23) h18

theorem solve_leaf_387 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_387 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9722050968430434 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h30 h11 (dual_174 w h25 h30 h26) h9 h29 h27 (dual_175 w h25 h30 h26 h23) h18

theorem solve_leaf_388 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_388 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150103025748000 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 (dual_176 w h28 h26) h28 h30 h20 h27 (dual_177 w h28 h26 h23) h18

theorem solve_leaf_389 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_389 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h29 := h 8578290374535390 (by decide +kernel)
  exact region_54 w hm h14 h20 h11 (dual_176 w h28 h26) h9 h29 h13 (dual_177 w h28 h26 h23) h18

theorem solve_leaf_390 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_390 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  exact region_187 w hm h3 (dual_172 w h25 h29) h30 h9 h21 h29 h27 h16 h19

theorem solve_leaf_391 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_391 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_189 w hm h3 h26 h30 h11 h21 h29 h27 h16 h19

theorem solve_leaf_392 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_392 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 10293249272858596 (by decide +kernel)
  exact region_162 w hm h14 h29 h25 h30 h9 h21 h27 (dual_173 w h26 h23) h19

theorem solve_leaf_393 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_393 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 10865134938494753 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 8007092070107228 (by decide +kernel)
  exact region_166 w hm h14 h29 h26 h30 h28 h21 h27 (dual_173 w h26 h23) h19

theorem solve_leaf_394 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_394 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h25 := h 8578972283168985 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9721374511081314 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_57 w hm h14 h30 h11 (dual_174 w h25 h30 h26) h9 h29 h27 (dual_175 w h25 h30 h26 h23) h19

theorem solve_leaf_395 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_395 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h27 := h 9150238317217824 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_164 w hm h14 h11 (dual_176 w h28 h26) h28 h30 h21 h27 (dual_177 w h28 h26 h23) h19

theorem solve_leaf_396 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_396 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9722050884544669 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h29 := h 8578966831884510 (by decide +kernel)
  have h30 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 (dual_176 w h28 h26) h9 h13 h29 h30 h19

theorem solve_leaf_397 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_397 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 9699722508490599 (by decide +kernel)
  have h29 := h 8578966831884510 (by decide +kernel)
  have h30 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h30 h13 (dual_171 w h29 h17 h23) h19

theorem solve_leaf_398 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_398 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h27 := h 6907295751370914 (by decide +kernel)
  have h28 := h 9678075955894434 (by decide +kernel)
  have h29 := h 9722056253233314 (by decide +kernel)
  exact region_131 w hm h10 h16 (dual_178 w h27 h24) (dual_179 w h26 h23) h9 h28 h26 h27 h29

theorem solve_leaf_399 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_399 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h29 := h 8578285089732510 (by decide +kernel)
  exact region_128 w hm h10 h16 h19 (dual_179 w h26 h23) h9 h29 h15 h26 h18

theorem solve_leaf_400 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_400 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h28 := h 8622265387071390 (by decide +kernel)
  have h29 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 (dual_180 w h23 h28 h17) h9 h29 h20 h28 h15

theorem solve_leaf_401 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_401 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h29 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h29 h20 h26 h15

theorem solve_leaf_402 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_402 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 8578285091023075 (by decide +kernel)
  have h29 := h 10821836383307873 (by decide +kernel)
  exact region_169 w hm h10 h28 (dual_181 w h29 h26 h23) h9 h20 h24 h26 h29 h18

theorem solve_leaf_403 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_403 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h27 := h 11393045591594910 (by decide +kernel)
  have h30 := h 6906619294021794 (by decide +kernel)
  exact region_130 w hm h10 h16 h30 (dual_179 w h26 h23) h9 h20 h27 h26 h18

theorem solve_leaf_404 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_404 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h29 := h 7478504959657951 (by decide +kernel)
  have h30 := h 11393722048944030 (by decide +kernel)
  exact region_167 w hm h10 h16 (dual_179 w h26 h23) h29 h30 h20 h24 h26 h18

theorem solve_leaf_405 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_405 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9722056251942749 (by decide +kernel)
  have h29 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 h28 h29 h9 h20 h24 (dual_159 w h28 h26) h16 h18

theorem solve_leaf_406 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_406 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 9721369059796839 (by decide +kernel)
  have h28 := h 9722056251942749 (by decide +kernel)
  have h29 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 (dual_182 w h28 h26 h23 h16) h29 h11 h20 h24 (dual_159 w h28 h26) h16 h18

theorem solve_leaf_407 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_407 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h27 := h 8599937009727395 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  exact region_50 w hm h14 (dual_183 w h26 h27) h16 (dual_184 w h26 h28) (dual_185 w h23 h27) h9 (dual_186 w h20 h28) h24 h18

theorem solve_leaf_408 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_408 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 8599937009727395 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 (dual_187 w h23 h28) h29 h11 h20 h24 (dual_188 w h23 h27 h28 h29) h16 h18

theorem solve_leaf_409 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_409 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h30 := h 9150033232795617 (by decide +kernel)
  exact region_26 w hm h14 h26 h16 h19 h23 h9 h30 h15 h18

theorem solve_leaf_410 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_410 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h29 := h 7478494139684841 (by decide +kernel)
  have h30 := h 9150308110170207 (by decide +kernel)
  have h31 := h 10249274344208361 (by decide +kernel)
  exact region_29 w hm h14 h26 h16 (dual_189 w h29 h24) h23 h9 h31 h29 h30

theorem solve_leaf_411 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_411 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h31 := h 8051066998757463 (by decide +kernel)
  exact region_27 w hm h14 h26 h16 (dual_190 w h25 h24) h17 h9 h31 h25 h15

theorem solve_leaf_412 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_412 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h29 := h 10821847203280983 (by decide +kernel)
  have h30 := h 7477817682335721 (by decide +kernel)
  exact region_28 w hm h14 h26 h16 h30 h23 h9 h25 h29 h18

theorem solve_leaf_413 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_413 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h27 := h 8599937009727395 (by decide +kernel)
  have h30 := h 10822523660630103 (by decide +kernel)
  exact region_61 w hm h14 h26 h16 h23 h27 h30 h25 h24 h18

theorem solve_leaf_414 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_414 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h28 := h 9721712655869794 (by decide +kernel)
  have h29 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 (dual_172 w h26 h28) h29 h9 h20 h24 h28 h16 h18

theorem solve_leaf_415 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_415 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9721712655869794 (by decide +kernel)
  have h29 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 (dual_191 w h23 h28 h16) h29 h11 h20 h24 h28 h16 h18

theorem solve_leaf_416 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_416 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 8578972283168985 (by decide +kernel)
  have h28 := h 8578628687096030 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h31 := h 10293249272858596 (by decide +kernel)
  exact region_161 w hm h14 h28 h26 h31 h9 h20 h24 h29 h18

theorem solve_leaf_417 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_417 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 8578628687096030 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 10865134938494753 (by decide +kernel)
  have h31 := h 8007092070107228 (by decide +kernel)
  exact region_165 w hm h14 h28 (dual_187 w h23 h29) h31 h30 h20 h24 h29 h18

theorem solve_leaf_418 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_418 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h27 := h 9700404333238429 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 7435206404471071 (by decide +kernel)
  have h31 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h31 h11 (dual_192 w h27 h31 h29 h23) h9 (dual_193 w h23 h20 h29 h25 h9) h24 (dual_194 w h30 h29) h18

theorem solve_leaf_419 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_419 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 7435206404471071 (by decide +kernel)
  have h31 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 (dual_195 w h30 h23 h29) h30 h31 h20 h24 (dual_194 w h30 h29) h18

theorem solve_leaf_420 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_420 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h27 := h 9700404333238429 (by decide +kernel)
  have h30 := h 9678070504609959 (by decide +kernel)
  have h31 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h31 h11 (dual_196 w h30 h23) h9 (dual_197 w h23 h27 h9 h25) h24 h30 h18

theorem solve_leaf_421 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_421 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  have h30 := h 9678070504609959 (by decide +kernel)
  have h31 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 (dual_196 w h30 h23) (dual_198 w h30 h29) h31 h20 h24 h30 h18

theorem solve_leaf_422 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_422 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h27 := h 9700404333238429 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  have h30 := h 8622270838355865 (by decide +kernel)
  have h31 := h 10249956170246116 (by decide +kernel)
  exact region_59 w hm h14 h29 h16 h23 h31 h30 (dual_199 w h27 h25) h24 h18

theorem solve_leaf_423 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_423 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 8863884241946601 (by decide +kernel)
  have h27 := h 9700404333238429 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  have h31 := h 8050385172719708 (by decide +kernel)
  exact region_50 w hm h14 h29 h16 h27 h31 h9 (dual_199 w h27 h25) h24 h18

theorem solve_leaf_424 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_424 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h30 := h 9721712655869794 (by decide +kernel)
  have h31 := h 9150169598003296 (by decide +kernel)
  exact region_186 w hm h3 (dual_200 w h25 h20 h30) h31 h9 h20 h24 h30 h16 h18

theorem solve_leaf_425 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_425 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 9721712655869794 (by decide +kernel)
  have h31 := h 9150171744962528 (by decide +kernel)
  exact region_188 w hm h3 (dual_187 w h23 h29) h31 h11 h20 h24 h30 h16 h18

theorem solve_leaf_426 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_426 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 8578628687096030 (by decide +kernel)
  have h31 := h 10293249272858596 (by decide +kernel)
  exact region_161 w hm h14 h30 (dual_201 w h25 h20) h31 h9 h20 h24 h29 h18

theorem solve_leaf_427 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_427 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 10865134938494753 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 8578628687096030 (by decide +kernel)
  have h31 := h 8007092070107228 (by decide +kernel)
  exact region_165 w hm h14 h30 (dual_187 w h23 h29) h31 h28 h20 h24 h29 h18

theorem solve_leaf_428 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_428 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 9414117903702118 (by decide +kernel)
  have h28 := h 10865134938494753 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  have h30 := h 10249956170246116 (by decide +kernel)
  exact region_59 w hm h14 h29 h16 h23 h30 (dual_202 w h28 h29) h27 h24 h18

theorem solve_leaf_429 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_429 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h27 := h 9414117903702118 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  have h30 := h 8050385172719708 (by decide +kernel)
  exact region_50 w hm h14 h29 h16 (dual_203 w h25 h27) h30 h9 h27 h24 h18

theorem solve_leaf_430 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_430 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h29 := h 9678070504609959 (by decide +kernel)
  have h30 := h 9722050968430434 (by decide +kernel)
  have h31 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h31 h11 (dual_196 w h29 h23) h9 h30 h24 h29 h18

theorem solve_leaf_431 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_431 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h29 := h 9678070504609959 (by decide +kernel)
  have h31 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 (dual_196 w h29 h23) h28 h31 h20 h24 h29 h18

theorem solve_leaf_432 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_432 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h29 := h 9678070504609959 (by decide +kernel)
  have h30 := h 8578290374535390 (by decide +kernel)
  exact region_54 w hm h14 h20 h11 (dual_196 w h29 h23) h9 h30 h13 h29 h18

theorem solve_leaf_433 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_433 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 9414117903702118 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h29 := h 8622270838355865 (by decide +kernel)
  have h30 := h 10249956170246116 (by decide +kernel)
  exact region_59 w hm h14 (dual_204 w h29 h28) h16 h23 h30 h29 h27 h24 h18

theorem solve_leaf_434 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_434 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h27 := h 9414117903702118 (by decide +kernel)
  have h28 := h 7435206404471071 (by decide +kernel)
  have h29 := h 8622270838355865 (by decide +kernel)
  have h30 := h 8050385172719708 (by decide +kernel)
  exact region_50 w hm h14 (dual_204 w h29 h28) h16 (dual_203 w h25 h27) h30 h9 h27 h24 h18

theorem solve_leaf_435 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_435 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h29 := h 9722050968430434 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_56 w hm h14 h30 h11 (dual_196 w h28 h23) h9 h29 h24 h28 h18

theorem solve_leaf_436 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_436 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 8886223439263706 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_163 w hm h14 h11 (dual_196 w h28 h23) (dual_205 w h28 h27 h20) h30 h20 h24 h28 h18

theorem solve_leaf_437 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_437 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h29 := h 8578290374535390 (by decide +kernel)
  exact region_54 w hm h14 h20 h11 (dual_196 w h28 h23) h9 h29 h13 h28 h18

theorem solve_leaf_438 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_438 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h28 := h 8622270838355865 (by decide +kernel)
  have h30 := h 9141374578718817 (by decide +kernel)
  exact region_22 w hm h14 h20 h16 h28 h23 h9 h30 h13 h18

theorem solve_leaf_439 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_439 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h28 := h 8622270838355865 (by decide +kernel)
  have h29 := h 9414123272390753 (by decide +kernel)
  have h30 := h 9158966764247007 (by decide +kernel)
  have h31 := h 9677732275935399 (by decide +kernel)
  exact region_24 w hm h14 h20 h16 h28 h23 h29 h30 h31 h18

theorem solve_leaf_440 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_440 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 10776835948660848 (by decide +kernel)
  have h29 := h 9414123272390753 (by decide +kernel)
  have h31 := h 8622609067030425 (by decide +kernel)
  exact region_23 w hm h14 h20 h16 h24 h23 (dual_206 w h31 h29) h26 h31 h18

theorem solve_leaf_441 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_441 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h27 := h 8886223439263706 (by decide +kernel)
  have h30 := h 9413779675027558 (by decide +kernel)
  have h31 := h 8314332404938914 (by decide +kernel)
  exact region_20 w hm h14 h20 h16 h27 h25 h31 h9 h30 h18

theorem solve_leaf_442 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_442 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h27 := h 8886223439263706 (by decide +kernel)
  have h29 := h 8886218070575071 (by decide +kernel)
  have h30 := h 9413779675027558 (by decide +kernel)
  have h31 := h 9986008938026910 (by decide +kernel)
  exact region_25 w hm h14 h20 h16 h27 h23 h31 h29 h30 h18

theorem solve_leaf_443 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_443 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 10776835948660848 (by decide +kernel)
  have h29 := h 8886218070575071 (by decide +kernel)
  have h30 := h 8886561667938266 (by decide +kernel)
  exact region_23 w hm h14 h20 h16 h24 h23 h30 h26 (dual_207 w h30 h29) h18

theorem solve_leaf_444 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_444 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h26 := h 7523505394304976 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 9721712655869794 (by decide +kernel)
  exact region_186 w hm h3 (dual_200 w h25 h20 h30) (dual_208 w h26 h16 h21 h29 h24) h9 h20 h24 h30 h16 h18

theorem solve_leaf_445 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_445 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h26 := h 7523505394304976 (by decide +kernel)
  have h29 := h 10271602721552356 (by decide +kernel)
  have h30 := h 8578628687096030 (by decide +kernel)
  exact region_161 w hm h14 h30 (dual_201 w h25 h20) (dual_209 w h26 h21 h29 h24) h9 h20 h24 h29 h18

theorem solve_leaf_446 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_446 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h26 := h 7523505394304976 (by decide +kernel)
  have h28 := h 9414117903702118 (by decide +kernel)
  have h29 := h 8028738621413468 (by decide +kernel)
  exact region_50 w hm h14 h29 h16 (dual_203 w h25 h28) (dual_210 w h26 h28 h24) h9 h28 h24 h18

theorem solve_leaf_447 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_447 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h26 := h 7523505394304976 (by decide +kernel)
  have h28 := h 8886223439263706 (by decide +kernel)
  have h29 := h 9413779675027558 (by decide +kernel)
  exact region_20 w hm h14 h20 h16 h28 h25 (dual_211 w h26 h29) h9 h29 h18

theorem solve_leaf_448 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_448 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h27 := h 10249274344208361 (by decide +kernel)
  have h29 := h 8886561667938266 (by decide +kernel)
  have h30 := h 8314332404938914 (by decide +kernel)
  exact region_19 w hm h14 h20 h16 h24 h25 h30 h29 h27 h18

theorem solve_leaf_449 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_449 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h26 := h 7523505394304976 (by decide +kernel)
  have h27 := h 10249274344208361 (by decide +kernel)
  have h30 := h 9986008938026910 (by decide +kernel)
  exact region_21 w hm h14 h20 h16 h24 h23 h30 h26 h27 h18

theorem solve_leaf_450 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_450 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h30 := h 8873092651030560 (by decide +kernel)
  exact region_15 w hm h14 h20 h25 h16 h24 h17 (dual_212 w h28 h30) h30 h15

theorem solve_leaf_451 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_451 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 8051066998757463 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 8314332404938914 (by decide +kernel)
  have h30 := h 9427248691935264 (by decide +kernel)
  exact region_14 w hm h14 h20 h27 h16 h24 h30 h29 h28 h18

theorem solve_leaf_452 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_452 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h27 := h 8051066998757463 (by decide +kernel)
  have h30 := h 11085112610752359 (by decide +kernel)
  exact region_9 w hm h14 h20 h27 h16 h24 h17 h30 h13 h18

theorem solve_leaf_453 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_453 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 9986008938026910 (by decide +kernel)
  have h30 := h 7215228732213465 (by decide +kernel)
  exact region_2 w hm h14 h20 h29 h30 h16 h24 h17 h28 h18

theorem solve_leaf_454 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_454 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h25 := h 9436457101019223 (by decide +kernel)
  have h28 := h 8314676002302109 (by decide +kernel)
  have h29 := h 8600275238401955 (by decide +kernel)
  have h30 := h 9435769907582758 (by decide +kernel)
  exact region_15 w hm h14 h20 h25 h16 h24 h17 h30 (dual_213 w h28 h29) h15

theorem solve_leaf_455 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_455 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h29 := h 8600275238401955 (by decide +kernel)
  have h30 := h 8864571435383066 (by decide +kernel)
  exact region_13 w hm h14 h20 h9 h16 h24 h30 h17 h29 h15

theorem solve_leaf_456 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_456 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 8314676002302109 (by decide +kernel)
  have h30 := h 9145772624971872 (by decide +kernel)
  exact region_8 w hm h14 h20 h9 h16 h24 h28 h30 h13 h0

theorem solve_leaf_457 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_457 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h24 := h 9150103025748000 (by decide +kernel)
  have h28 := h 8314676002302109 (by decide +kernel)
  have h29 := h 9700066104563869 (by decide +kernel)
  have h30 := h 9154568717993952 (by decide +kernel)
  exact region_1 w hm h14 h20 h29 h30 h16 h24 h28 h17 h0

theorem solve_leaf_458 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_458 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h31 := h 8578285091023075 (by decide +kernel)
  exact region_170 w hm h10 h31 (dual_187 w h23 h28) h9 h21 (dual_214 w h31 h29) h24 (dual_215 w h23 h26 h28) h19

theorem solve_leaf_459 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_459 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150169598003296 (by decide +kernel)
  have h31 := h 9722056251942749 (by decide +kernel)
  exact region_187 w hm h3 h31 h30 h9 h21 h29 h24 h16 h19

theorem solve_leaf_460 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_460 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  have h30 := h 9150171744962528 (by decide +kernel)
  exact region_189 w hm h3 (dual_187 w h23 h28) h30 h11 h21 h29 h24 h16 h19

theorem solve_leaf_461 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_461 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h31 := h 9721369059796839 (by decide +kernel)
  exact region_170 w hm h10 (dual_216 w h31 h29) (dual_187 w h23 h28) h9 h21 h31 h24 (dual_215 w h23 h26 h28) h19

theorem solve_leaf_462 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_462 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 10293249272858596 (by decide +kernel)
  have h31 := h 8578972283168985 (by decide +kernel)
  exact region_162 w hm h14 h29 h31 h30 h9 h21 h24 h28 h19

theorem solve_leaf_463 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_463 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 10865134938494753 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  have h30 := h 8007092070107228 (by decide +kernel)
  exact region_166 w hm h14 h29 (dual_187 w h23 h28) h30 h27 h21 h24 h28 h19

theorem solve_leaf_464 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_464 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h27 := h 10865134938494753 (by decide +kernel)
  have h28 := h 8028738621413468 (by decide +kernel)
  have h29 := h 9413779675027558 (by decide +kernel)
  exact region_60 w hm h14 h28 h16 h23 h26 (dual_202 w h27 h28) h29 h24 h19

theorem solve_leaf_465 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_465 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 10865134938494753 (by decide +kernel)
  have h28 := h 8028738621413468 (by decide +kernel)
  have h29 := h 8886561667938266 (by decide +kernel)
  have h30 := h 10777174177335408 (by decide +kernel)
  exact region_55 w hm h14 h21 h16 h23 h29 h30 (dual_202 w h27 h28) h24 h19

theorem solve_leaf_466 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_466 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 10249274344208361 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h29 := h 8886561667938266 (by decide +kernel)
  have h30 := h 7523167165630416 (by decide +kernel)
  exact region_52 w hm h14 h21 h16 h23 (dual_217 w h29 h26) h30 h25 h24 h19

theorem solve_leaf_467 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_467 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h29 := h 9721374511081314 (by decide +kernel)
  have h30 := h 6863320738834914 (by decide +kernel)
  exact region_57 w hm h14 h30 h11 (dual_196 w h28 h23) h9 h29 h24 h28 h19

theorem solve_leaf_468 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_468 w) : Sparse w := by
  have h11 := h 9722050969720989 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 7435206404471071 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h30 := h 11437020604130910 (by decide +kernel)
  exact region_164 w hm h14 h11 (dual_196 w h28 h23) h27 h30 h21 h24 h28 h19

theorem solve_leaf_469 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_469 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h29 := h 8578966831884510 (by decide +kernel)
  have h30 := h 10820478183806763 (by decide +kernel)
  exact region_58 w hm h14 h21 h11 (dual_218 w h23 h29 h17) h9 h13 h29 h30 h19

theorem solve_leaf_470 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_470 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h28 := h 9678070504609959 (by decide +kernel)
  have h30 := h 7479863159159061 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 h30 h13 h28 h19

theorem solve_leaf_471 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_471 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h27 := h 7435206404471071 (by decide +kernel)
  have h28 := h 8622270838355865 (by decide +kernel)
  have h29 := h 9413779675027558 (by decide +kernel)
  exact region_60 w hm h14 (dual_204 w h28 h27) h16 h23 h26 h28 h29 h24 h19

theorem solve_leaf_472 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_472 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 8622270838355865 (by decide +kernel)
  have h29 := h 8886561667938266 (by decide +kernel)
  have h30 := h 10777174177335408 (by decide +kernel)
  exact region_55 w hm h14 h21 h16 h23 h29 h30 h28 h24 h19

theorem solve_leaf_473 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_473 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 10249274344208361 (by decide +kernel)
  have h26 := h 10249956170246116 (by decide +kernel)
  have h29 := h 8886561667938266 (by decide +kernel)
  have h30 := h 7523167165630416 (by decide +kernel)
  exact region_52 w hm h14 h21 h16 h23 (dual_217 w h29 h26) h30 h25 h24 h19

theorem solve_leaf_474 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_474 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h28 := h 6906619294021794 (by decide +kernel)
  have h29 := h 9678075955894434 (by decide +kernel)
  have h30 := h 9722056253233314 (by decide +kernel)
  exact region_131 w hm h10 h16 h28 (dual_179 w h27 h23) h9 h29 h27 (dual_219 w h28 h24) h30

theorem solve_leaf_475 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_475 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h30 := h 8578285089732510 (by decide +kernel)
  exact region_128 w hm h10 h16 h19 (dual_179 w h27 h23) h9 h30 h15 h27 h18

theorem solve_leaf_476 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_476 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h29 := h 8622265387071390 (by decide +kernel)
  have h30 := h 10777179628619883 (by decide +kernel)
  exact region_132 w hm h10 h16 h21 (dual_180 w h23 h29 h17) h9 h30 h20 h29 h15

theorem solve_leaf_477 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_477 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h30 := h 7523161714345941 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 h30 h20 h27 h15

theorem solve_leaf_478 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_478 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h29 := h 8578285091023075 (by decide +kernel)
  have h30 := h 10821836383307873 (by decide +kernel)
  exact region_170 w hm h10 h29 (dual_220 w h26 h30) h9 h21 h27 h24 h30 h19

theorem solve_leaf_479 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_479 w) : Sparse w := by
  have h10 := h 9722056254564189 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h28 := h 11393722048944030 (by decide +kernel)
  have h30 := h 7478504959657951 (by decide +kernel)
  exact region_168 w hm h10 h16 (dual_179 w h27 h23) h30 h28 h21 h27 h24 h19

theorem solve_leaf_480 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_480 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h27 := h 9721369059796839 (by decide +kernel)
  have h29 := h 9722056251942749 (by decide +kernel)
  exact region_187 w hm h3 h29 (dual_221 w h26 h16) h9 h21 (dual_159 w h29 h27) h24 h16 h19

theorem solve_leaf_481 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_481 w) : Sparse w := by
  have h3 := h 9150170671745056 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 9721712655869794 (by decide +kernel)
  exact region_187 w hm h3 (dual_172 w h27 h29) (dual_221 w h26 h16) h9 h21 h29 h24 h16 h19

theorem solve_leaf_482 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_482 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h28 := h 10271602721552356 (by decide +kernel)
  have h29 := h 8578628687096030 (by decide +kernel)
  exact region_162 w hm h14 h29 h27 (dual_222 w h26 h28) h9 h21 h24 h28 h19

theorem solve_leaf_483 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_483 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h18 := h 8314676002302114 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h30 := h 9150033232795617 (by decide +kernel)
  exact region_26 w hm h14 h27 h16 h19 h23 h9 h30 h15 h18

theorem solve_leaf_484 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_484 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 10249274344208361 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 7477817682335721 (by decide +kernel)
  have h30 := h 9150308110170207 (by decide +kernel)
  exact region_29 w hm h14 h27 h16 h29 h23 h9 h25 (dual_223 w h29 h24) h30

theorem solve_leaf_485 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_485 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 10822523660630103 (by decide +kernel)
  have h31 := h 9413779675027558 (by decide +kernel)
  have h32 := h 8599937009727395 (by decide +kernel)
  exact region_62 w hm h14 h27 h16 h23 h32 h29 (dual_224 w h32 h31) h24 h19

theorem solve_leaf_486 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_486 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h28 := h 8028738621413468 (by decide +kernel)
  have h31 := h 9413779675027558 (by decide +kernel)
  have h32 := h 9700404333238429 (by decide +kernel)
  exact region_51 w hm h14 h28 h16 h32 h26 h9 h31 h24 h19

theorem solve_leaf_487 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_487 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 8578972283168985 (by decide +kernel)
  have h29 := h 10822523660630103 (by decide +kernel)
  have h31 := h 8886561667938266 (by decide +kernel)
  have h32 := h 8863546013272041 (by decide +kernel)
  exact region_62 w hm h14 h27 h16 h23 (dual_225 w h31 h32) h29 h32 h24 h19

theorem solve_leaf_488 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_488 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 10249274344208361 (by decide +kernel)
  have h30 := h 8313994176264354 (by decide +kernel)
  have h31 := h 8886561667938266 (by decide +kernel)
  have h32 := h 9436795329693783 (by decide +kernel)
  exact region_49 w hm h14 h21 h16 h32 h30 h31 h25 h24 h19

theorem solve_leaf_489 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_489 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h23 := h 8600618834475225 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 10249274344208361 (by decide +kernel)
  have h26 := h 8050385172719708 (by decide +kernel)
  have h30 := h 9986347166701470 (by decide +kernel)
  exact region_52 w hm h14 h21 h16 h23 h30 (dual_226 w h30 h26) h25 h24 h19

theorem solve_leaf_490 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_490 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h26 := h 9145840270706784 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 8313994176264354 (by decide +kernel)
  exact region_17 w hm h14 h21 h25 h16 (dual_227 w h9 h28 h26) h29 h28 h24 h19

theorem solve_leaf_491 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_491 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h27 := h 9721374511081314 (by decide +kernel)
  have h30 := h 11085450839426919 (by decide +kernel)
  exact region_11 w hm h14 h21 h25 h16 h17 h30 h27 h24 h19

theorem solve_leaf_492 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_492 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 9986347166701470 (by decide +kernel)
  have h30 := h 7214890503538905 (by decide +kernel)
  exact region_4 w hm h14 h21 h29 h30 h16 h17 h28 h24 h19

theorem solve_leaf_493 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_493 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 9145840270706784 (by decide +kernel)
  have h27 := h 9721374511081314 (by decide +kernel)
  have h28 := h 8314676002302109 (by decide +kernel)
  have h29 := h 9150103025748001 (by decide +kernel)
  exact region_10 w hm h14 h21 h9 h16 h28 h26 h27 h24 h29

theorem solve_leaf_494 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_494 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 9721374511081314 (by decide +kernel)
  have h29 := h 9150238317217823 (by decide +kernel)
  have h30 := h 9145772624971873 (by decide +kernel)
  exact region_5 w hm h14 h21 h9 h29 h16 h19 h30 (dual_228 w h27 h29) h0

theorem solve_leaf_495 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_495 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h29 := h 9150238317217823 (by decide +kernel)
  have h30 := h 9154568717993951 (by decide +kernel)
  exact region_0 w hm h14 h21 h15 h30 h29 h16 h19 h17 h0

theorem solve_leaf_496 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_496 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h11 := h 9722050969720989 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h27 := h 8578966831884510 (by decide +kernel)
  have h30 := h 9678070504609959 (by decide +kernel)
  exact region_53 w hm h14 h21 h11 h17 h9 (dual_229 w h25 h27) h13 h30 h19

theorem solve_leaf_497 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_497 w) : Sparse w := by
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8578966831884510 (by decide +kernel)
  have h29 := h 10249956170246116 (by decide +kernel)
  have h30 := h 8622270838355865 (by decide +kernel)
  exact region_12 w hm h14 h21 h30 h16 h17 h29 h27 h13 h19

theorem solve_leaf_498 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_498 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h28 := h 9414461501065313 (by decide +kernel)
  have h29 := h 8050385172719708 (by decide +kernel)
  exact region_7 w hm h14 h21 h9 h29 h16 h17 h28 h13 h19

theorem solve_leaf_499 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_499 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h13 := h 9721712739755874 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8578966831884510 (by decide +kernel)
  have h28 := h 8885879841900511 (by decide +kernel)
  have h30 := h 8578628603209955 (by decide +kernel)
  exact region_6 w hm h14 h21 h9 h27 h16 h28 h17 h13 h30

theorem solve_leaf_500 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_500 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8578966831884510 (by decide +kernel)
  have h29 := h 9145772624971873 (by decide +kernel)
  have h30 := h 9721712739755869 (by decide +kernel)
  exact region_5 w hm h14 h21 h9 (dual_230 w h30 h27) h16 h19 h29 h30 h0

theorem solve_leaf_501 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_501 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h27 := h 8578966831884510 (by decide +kernel)
  have h29 := h 9154568717993951 (by decide +kernel)
  exact region_0 w hm h14 h21 h15 h29 (dual_231 w h27 h17 h29) h16 h19 h17 h0

theorem solve_leaf_502 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_502 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h10 := h 9722056254564189 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h20 := h 8292685853632674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h29 := h 9721369059796839 (by decide +kernel)
  exact region_129 w hm h10 h16 h21 h17 h9 (dual_232 w h29 h25) h20 h29 h15

theorem solve_leaf_503 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_503 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h29 := h 8578972283168985 (by decide +kernel)
  have h30 := h 8863546013272041 (by decide +kernel)
  exact region_27 w hm h14 h29 h16 h30 h17 h9 h25 (dual_233 w h30 h24) h15

theorem solve_leaf_504 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_504 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h27 := h 8873025005295648 (by decide +kernel)
  have h28 := h 9435431678908198 (by decide +kernel)
  have h30 := h 9436795329693783 (by decide +kernel)
  exact region_18 w hm h14 h21 h30 h16 h17 h28 h27 h24 h15

theorem solve_leaf_505 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_505 w) : Sparse w := by
  have h9 := h 9722056337119069 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 8864909664057626 (by decide +kernel)
  have h30 := h 8599937009727395 (by decide +kernel)
  exact region_16 w hm h14 h21 h9 h16 h28 h17 h30 h24 h15

theorem solve_leaf_506 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_506 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 9154501072259040 (by decide +kernel)
  have h27 := h 8873025005295648 (by decide +kernel)
  have h28 := h 8864909664057626 (by decide +kernel)
  have h29 := h 9150103025748001 (by decide +kernel)
  have h30 := h 9700404333238429 (by decide +kernel)
  exact region_3 w hm h14 h21 h30 h26 h16 (dual_234 w h28 h27) h17 h24 h29

theorem solve_leaf_507 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_507 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9154501072259040 (by decide +kernel)
  have h29 := h 9150238317217823 (by decide +kernel)
  exact region_0 w hm h14 h21 h15 (dual_235 w h29 h26) h29 h16 h19 h17 h0

theorem solve_leaf_508 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_508 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h27 := h 9427316337670176 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 8313994176264354 (by decide +kernel)
  exact region_17 w hm h14 h21 h25 h16 h27 h29 h28 h24 h19

theorem solve_leaf_509 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_509 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h25 := h 8051066998757463 (by decide +kernel)
  have h26 := h 9154501072259040 (by decide +kernel)
  have h30 := h 11085450839426919 (by decide +kernel)
  exact region_11 w hm h14 h21 h25 h16 h17 h30 (dual_236 w h17 h26) h24 h19

theorem solve_leaf_510 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_510 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h28 := h 9985665340663715 (by decide +kernel)
  have h29 := h 9986347166701470 (by decide +kernel)
  have h30 := h 7214890503538905 (by decide +kernel)
  exact region_4 w hm h14 h21 h29 h30 h16 h17 h28 h24 h19

theorem solve_leaf_511 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_511 w) : Sparse w := by
  have h14 := h 9721712657180514 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h24 := h 9150238317217824 (by decide +kernel)
  have h26 := h 9154501072259040 (by decide +kernel)
  have h27 := h 9427316337670176 (by decide +kernel)
  have h28 := h 8314676002302109 (by decide +kernel)
  have h29 := h 9150103025748001 (by decide +kernel)
  exact region_3 w hm h14 h21 (dual_237 w h28 h27) h26 h16 h28 h17 h24 h29

theorem solve_leaf_512 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_leaf_512 w) : Sparse w := by
  have h0 := h 9150170671482913 (by decide +kernel)
  have h14 := h 9721712657180514 (by decide +kernel)
  have h15 := h 9700066104563874 (by decide +kernel)
  have h16 := h 9700060737165474 (by decide +kernel)
  have h17 := h 9699722507200674 (by decide +kernel)
  have h19 := h 8314337773627554 (by decide +kernel)
  have h21 := h 8292347624958114 (by decide +kernel)
  have h26 := h 9154501072259040 (by decide +kernel)
  have h29 := h 9150238317217823 (by decide +kernel)
  exact region_0 w hm h14 h21 h15 (dual_235 w h29 h26) h29 h16 h19 h17 h0

end W160NineRouting
