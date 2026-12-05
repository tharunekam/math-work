import Mathlib

namespace W160NineRouting
open scoped BigOperators
open W160NineMeaning W160LinearMeaning W160AllCells

theorem solve_node_8 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_8 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006742936283878 w
  · exact solve_leaf_1 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293598406681946 w := by
      rw [opposite 8006742936283878 10293598406681946 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_2 w hm (extend h hn)

theorem solve_node_7 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_7 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677732274645474 w
  · exact solve_leaf_0 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622609068320350 w := by
      rw [opposite 9677732274645474 8622609068320350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_8 w hm (extend h hn)

theorem solve_node_10 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_10 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290373245155 w
  · exact solve_leaf_3 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050969720669 w := by
      rw [opposite 8578290373245155 9722050969720669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_4 w hm (extend h hn)

theorem solve_node_9 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_9 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971873 w
  · exact solve_node_10 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717993951 w := by
      rw [opposite 9145772624971873 9154568717993951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_5 w hm (extend h hn)

theorem solve_node_6 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_6 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434524409371241 w
  · exact solve_node_7 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865816933594583 w := by
      rw [opposite 7434524409371241 10865816933594583 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_9 w hm (extend h hn)

theorem solve_node_13 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_13 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_6 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_7 w hm (extend h hn)

theorem solve_node_14 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_14 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971873 w
  · exact solve_leaf_8 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717993951 w := by
      rw [opposite 9145772624971873 9154568717993951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_9 w hm (extend h hn)

theorem solve_node_12 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_12 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150238317217888 w
  · exact solve_node_13 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150103025747936 w := by
      rw [opposite 9150238317217888 9150103025747936 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_14 w hm (extend h hn)

theorem solve_node_15 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_15 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_10 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_11 w hm (extend h hn)

theorem solve_node_11 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_11 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_12 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_15 w hm (extend h hn)

theorem solve_node_5 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_5 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952144570275 w
  · exact solve_node_6 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389198395549 w := by
      rw [opposite 8577952144570275 9722389198395549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_11 w hm (extend h hn)

theorem solve_node_18 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_18 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150238317217888 w
  · exact solve_leaf_12 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150103025747936 w := by
      rw [opposite 9150238317217888 9150103025747936 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_13 w hm (extend h hn)

theorem solve_node_19 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_19 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028062080177638 w
  · exact solve_leaf_14 w hm (extend h hp)
  · have hn : 0 ≤ eval 10272279262788186 w := by
      rw [opposite 8028062080177638 10272279262788186 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_15 w hm (extend h hn)

theorem solve_node_17 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_17 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_node_18 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_19 w hm (extend h hn)

theorem solve_node_21 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_21 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_16 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_17 w hm (extend h hn)

theorem solve_node_23 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_23 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028400308852198 w
  · exact solve_leaf_19 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271941034113626 w := by
      rw [opposite 8028400308852198 10271941034113626 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_20 w hm (extend h hn)

theorem solve_node_22 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_22 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_18 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_23 w hm (extend h hn)

theorem solve_node_20 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_20 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971809 w
  · exact solve_node_21 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717994015 w := by
      rw [opposite 9145772624971809 9154568717994015 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_22 w hm (extend h hn)

theorem solve_node_16 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_16 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_17 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_20 w hm (extend h hn)

theorem solve_node_4 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_4 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145704979236897 w
  · exact solve_node_5 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154636363728927 w := by
      rw [opposite 9145704979236897 9154636363728927 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_16 w hm (extend h hn)

theorem solve_node_26 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_26 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8873092651030560 w
  · exact solve_leaf_21 w hm (extend h hp)
  · have hn : 0 ≤ eval 9427248691935264 w := by
      rw [opposite 8873092651030560 9427248691935264 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_22 w hm (extend h hn)

theorem solve_node_28 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_28 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_23 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_24 w hm (extend h hn)

theorem solve_node_30 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_30 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700066104563554 w
  · exact solve_leaf_25 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600275238402270 w := by
      rw [opposite 9700066104563554 8600275238402270 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_26 w hm (extend h hn)

theorem solve_node_32 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_32 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028400308852198 w
  · exact solve_leaf_28 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271941034113626 w := by
      rw [opposite 8028400308852198 10271941034113626 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_29 w hm (extend h hn)

theorem solve_node_31 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_31 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314337773627234 w
  · exact solve_leaf_27 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986003569338590 w := by
      rw [opposite 8314337773627234 9986003569338590 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_32 w hm (extend h hn)

theorem solve_node_29 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_29 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8873025005295648 w
  · exact solve_node_30 w hm (extend h hp)
  · have hn : 0 ≤ eval 9427316337670176 w := by
      rw [opposite 8873025005295648 9427316337670176 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_31 w hm (extend h hn)

theorem solve_node_27 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_27 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971809 w
  · exact solve_node_28 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717994015 w := by
      rw [opposite 9145772624971809 9154568717994015 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_29 w hm (extend h hn)

theorem solve_node_25 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_25 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_26 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_27 w hm (extend h hn)

theorem solve_node_35 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_35 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8873092651030560 w
  · exact solve_leaf_30 w hm (extend h hp)
  · have hn : 0 ≤ eval 9427248691935264 w := by
      rw [opposite 8873092651030560 9427248691935264 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_31 w hm (extend h hn)

theorem solve_node_37 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_37 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435780643669473 w
  · exact solve_leaf_32 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864560699296351 w := by
      rw [opposite 9435780643669473 8864560699296351 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_33 w hm (extend h hn)

theorem solve_node_38 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_38 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436118872344033 w
  · exact solve_leaf_34 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864222470621791 w := by
      rw [opposite 9436118872344033 8864222470621791 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_35 w hm (extend h hn)

theorem solve_node_36 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_36 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_37 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_38 w hm (extend h hn)

theorem solve_node_34 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_34 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_node_35 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_36 w hm (extend h hn)

theorem solve_node_40 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_40 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_37 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_38 w hm (extend h hn)

theorem solve_node_39 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_39 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_leaf_36 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_40 w hm (extend h hn)

theorem solve_node_33 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_33 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_node_34 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_39 w hm (extend h hn)

theorem solve_node_24 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_24 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821847203280353 w
  · exact solve_node_25 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478494139685471 w := by
      rw [opposite 10821847203280353 7478494139685471 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_33 w hm (extend h hn)

theorem solve_node_3 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_3 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699727875888994 w
  · exact solve_node_4 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600613467076830 w := by
      rw [opposite 9699727875888994 8600613467076830 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_24 w hm (extend h hn)

theorem solve_node_46 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_46 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478172014495076 w
  · exact solve_leaf_39 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822169328470748 w := by
      rw [opposite 7478172014495076 10822169328470748 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_40 w hm (extend h hn)

theorem solve_node_48 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_48 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906962806208679 w
  · exact solve_leaf_42 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393378536757145 w := by
      rw [opposite 6906962806208679 11393378536757145 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_43 w hm (extend h hn)

theorem solve_node_47 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_47 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628601919395 w
  · exact solve_leaf_41 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712741046429 w := by
      rw [opposite 8578628601919395 9721712741046429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_48 w hm (extend h hn)

theorem solve_node_45 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_45 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952144570275 w
  · exact solve_node_46 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389198395549 w := by
      rw [opposite 8577952144570275 9722389198395549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_47 w hm (extend h hn)

theorem solve_node_51 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_51 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434868174505956 w
  · exact solve_leaf_44 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865473168459868 w := by
      rw [opposite 7434868174505956 10865473168459868 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_45 w hm (extend h hn)

theorem solve_node_50 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_50 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_node_51 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_46 w hm (extend h hn)

theorem solve_node_53 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_53 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434868174505956 w
  · exact solve_leaf_47 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865473168459868 w := by
      rw [opposite 7434868174505956 10865473168459868 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_48 w hm (extend h hn)

theorem solve_node_52 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_52 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_node_53 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_49 w hm (extend h hn)

theorem solve_node_49 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_49 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_50 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_52 w hm (extend h hn)

theorem solve_node_44 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_44 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6862982508869799 w
  · exact solve_node_45 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437358834096025 w := by
      rw [opposite 6862982508869799 11437358834096025 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_49 w hm (extend h hn)

theorem solve_node_57 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_57 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050728770082593 w
  · exact solve_leaf_50 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249612572883231 w := by
      rw [opposite 8050728770082593 10249612572883231 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_51 w hm (extend h hn)

theorem solve_node_56 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_56 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702433 w
  · exact solve_node_57 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263391 w := by
      rw [opposite 9414117903702433 8886223439263391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_52 w hm (extend h hn)

theorem solve_node_60 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_60 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123271100513 w
  · exact solve_leaf_54 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886218071865311 w := by
      rw [opposite 9414123271100513 8886218071865311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_55 w hm (extend h hn)

theorem solve_node_59 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_59 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374578202721 w
  · exact solve_leaf_53 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966764763103 w := by
      rw [opposite 9141374578202721 9158966764763103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_60 w hm (extend h hn)

theorem solve_node_62 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_62 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702433 w
  · exact solve_leaf_57 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263391 w := by
      rw [opposite 9414117903702433 8886223439263391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_58 w hm (extend h hn)

theorem solve_node_61 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_61 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_56 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_62 w hm (extend h hn)

theorem solve_node_58 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_58 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070503320034 w
  · exact solve_node_59 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270839645790 w := by
      rw [opposite 9678070503320034 8622270839645790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_61 w hm (extend h hn)

theorem solve_node_55 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_55 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027873 w
  · exact solve_node_56 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667937951 w := by
      rw [opposite 9413779675027873 8886561667937951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_58 w hm (extend h hn)

theorem solve_node_64 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_64 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_leaf_59 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_60 w hm (extend h hn)

theorem solve_node_65 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_65 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_leaf_61 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_62 w hm (extend h hn)

theorem solve_node_63 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_63 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_64 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_65 w hm (extend h hn)

theorem solve_node_54 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_54 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028738621413153 w
  · exact solve_node_55 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271602721552671 w := by
      rw [opposite 8028738621413153 10271602721552671 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_63 w hm (extend h hn)

theorem solve_node_43 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_43 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677732274645474 w
  · exact solve_node_44 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622609068320350 w := by
      rw [opposite 9677732274645474 8622609068320350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_54 w hm (extend h hn)

theorem solve_node_70 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_70 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050728770082593 w
  · exact solve_leaf_63 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249612572883231 w := by
      rw [opposite 8050728770082593 10249612572883231 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_64 w hm (extend h hn)

theorem solve_node_71 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_71 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_leaf_65 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_66 w hm (extend h hn)

theorem solve_node_69 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_69 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_node_70 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_71 w hm (extend h hn)

theorem solve_node_73 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_73 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374578202721 w
  · exact solve_leaf_67 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966764763103 w := by
      rw [opposite 9141374578202721 9158966764763103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_68 w hm (extend h hn)

theorem solve_node_74 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_74 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864233206707876 w
  · exact solve_leaf_69 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436108136257948 w := by
      rw [opposite 8864233206707876 9436108136257948 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_70 w hm (extend h hn)

theorem solve_node_72 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_72 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123271100513 w
  · exact solve_node_73 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886218071865311 w := by
      rw [opposite 9414123271100513 8886218071865311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_74 w hm (extend h hn)

theorem solve_node_68 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_68 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027873 w
  · exact solve_node_69 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667937951 w := by
      rw [opposite 9413779675027873 8886561667937951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_72 w hm (extend h hn)

theorem solve_node_77 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_77 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070503320034 w
  · exact solve_leaf_72 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270839645790 w := by
      rw [opposite 9678070503320034 8622270839645790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_73 w hm (extend h hn)

theorem solve_node_76 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_76 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374578202721 w
  · exact solve_leaf_71 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966764763103 w := by
      rw [opposite 9141374578202721 9158966764763103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_77 w hm (extend h hn)

theorem solve_node_79 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_79 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10227622340328036 w
  · exact solve_leaf_74 w hm (extend h hp)
  · have hn : 0 ≤ eval 8072719002637788 w := by
      rw [opposite 10227622340328036 8072719002637788 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_75 w hm (extend h hn)

theorem solve_node_80 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_80 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10227960569002596 w
  · exact solve_leaf_76 w hm (extend h hp)
  · have hn : 0 ≤ eval 8072380773963228 w := by
      rw [opposite 10227960569002596 8072380773963228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_77 w hm (extend h hn)

theorem solve_node_78 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_78 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_79 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_80 w hm (extend h hn)

theorem solve_node_75 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_75 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971809 w
  · exact solve_node_76 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717994015 w := by
      rw [opposite 9145772624971809 9154568717994015 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_78 w hm (extend h hn)

theorem solve_node_67 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_67 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702433 w
  · exact solve_node_68 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263391 w := by
      rw [opposite 9414117903702433 8886223439263391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_75 w hm (extend h hn)

theorem solve_node_85 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_85 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050728770082593 w
  · exact solve_leaf_78 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249612572883231 w := by
      rw [opposite 8050728770082593 10249612572883231 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_79 w hm (extend h hn)

theorem solve_node_86 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_86 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10227622340328036 w
  · exact solve_leaf_80 w hm (extend h hp)
  · have hn : 0 ≤ eval 8072719002637788 w := by
      rw [opposite 10227622340328036 8072719002637788 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_81 w hm (extend h hn)

theorem solve_node_84 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_84 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702433 w
  · exact solve_node_85 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263391 w := by
      rw [opposite 9414117903702433 8886223439263391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_86 w hm (extend h hn)

theorem solve_node_88 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_88 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435780643669473 w
  · exact solve_leaf_82 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864560699296351 w := by
      rw [opposite 9435780643669473 8864560699296351 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_83 w hm (extend h hn)

theorem solve_node_87 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_87 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_node_88 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_84 w hm (extend h hn)

theorem solve_node_83 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_83 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699727875888994 w
  · exact solve_node_84 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600613467076830 w := by
      rw [opposite 9699727875888994 8600613467076830 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_87 w hm (extend h hn)

theorem solve_node_89 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_89 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_leaf_85 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_86 w hm (extend h hn)

theorem solve_node_82 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_82 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_node_83 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_89 w hm (extend h hn)

theorem solve_node_92 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_92 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6929285900040354 w
  · exact solve_leaf_88 w hm (extend h hp)
  · have hn : 0 ≤ eval 11371055442925470 w := by
      rw [opposite 6929285900040354 11371055442925470 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_89 w hm (extend h hn)

theorem solve_node_91 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_91 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_leaf_87 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_92 w hm (extend h hn)

theorem solve_node_93 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_93 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_leaf_90 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_91 w hm (extend h hn)

theorem solve_node_90 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_90 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_node_91 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_93 w hm (extend h hn)

theorem solve_node_81 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_81 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_node_82 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_90 w hm (extend h hn)

theorem solve_node_66 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_66 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436118872344033 w
  · exact solve_node_67 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864222470621791 w := by
      rw [opposite 9436118872344033 8864222470621791 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_81 w hm (extend h hn)

theorem solve_node_42 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_42 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145704979236897 w
  · exact solve_node_43 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154636363728927 w := by
      rw [opposite 9145704979236897 9154636363728927 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_66 w hm (extend h hn)

theorem solve_node_100 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_100 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050728770082593 w
  · exact solve_leaf_92 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249612572883231 w := by
      rw [opposite 8050728770082593 10249612572883231 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_93 w hm (extend h hn)

theorem solve_node_99 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_99 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027873 w
  · exact solve_node_100 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667937951 w := by
      rw [opposite 9413779675027873 8886561667937951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_94 w hm (extend h hn)

theorem solve_node_102 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_102 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_leaf_96 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_97 w hm (extend h hn)

theorem solve_node_101 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_101 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436118872344033 w
  · exact solve_leaf_95 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864222470621791 w := by
      rw [opposite 9436118872344033 8864222470621791 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_102 w hm (extend h hn)

theorem solve_node_98 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_98 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699727875888994 w
  · exact solve_node_99 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600613467076830 w := by
      rw [opposite 9699727875888994 8600613467076830 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_101 w hm (extend h hn)

theorem solve_node_105 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_105 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10227622340328036 w
  · exact solve_leaf_98 w hm (extend h hp)
  · have hn : 0 ≤ eval 8072719002637788 w := by
      rw [opposite 10227622340328036 8072719002637788 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_99 w hm (extend h hn)

theorem solve_node_106 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_106 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_leaf_100 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_101 w hm (extend h hn)

theorem solve_node_104 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_104 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435780643669473 w
  · exact solve_node_105 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864560699296351 w := by
      rw [opposite 9435780643669473 8864560699296351 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_106 w hm (extend h hn)

theorem solve_node_108 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_108 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10227960569002596 w
  · exact solve_leaf_102 w hm (extend h hp)
  · have hn : 0 ≤ eval 8072380773963228 w := by
      rw [opposite 10227960569002596 8072380773963228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_103 w hm (extend h hn)

theorem solve_node_109 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_109 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_leaf_104 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_105 w hm (extend h hn)

theorem solve_node_107 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_107 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436118872344033 w
  · exact solve_node_108 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864222470621791 w := by
      rw [opposite 9436118872344033 8864222470621791 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_109 w hm (extend h hn)

theorem solve_node_103 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_103 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_104 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_107 w hm (extend h hn)

theorem solve_node_97 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_97 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702433 w
  · exact solve_node_98 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263391 w := by
      rw [opposite 9414117903702433 8886223439263391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_103 w hm (extend h hn)

theorem solve_node_111 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_111 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699727875888994 w
  · exact solve_leaf_106 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600613467076830 w := by
      rw [opposite 9699727875888994 8600613467076830 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_107 w hm (extend h hn)

theorem solve_node_112 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_112 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6929285900040354 w
  · exact solve_leaf_108 w hm (extend h hp)
  · have hn : 0 ≤ eval 11371055442925470 w := by
      rw [opposite 6929285900040354 11371055442925470 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_109 w hm (extend h hn)

theorem solve_node_110 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_110 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821170745931233 w
  · exact solve_node_111 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479170597034591 w := by
      rw [opposite 10821170745931233 7479170597034591 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_112 w hm (extend h hn)

theorem solve_node_96 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_96 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_node_97 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_110 w hm (extend h hn)

theorem solve_node_115 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_115 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_leaf_110 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_111 w hm (extend h hn)

theorem solve_node_114 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_114 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_node_115 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_112 w hm (extend h hn)

theorem solve_node_117 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_117 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_leaf_113 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_114 w hm (extend h hn)

theorem solve_node_116 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_116 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_node_117 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_115 w hm (extend h hn)

theorem solve_node_113 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_113 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_114 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_116 w hm (extend h hn)

theorem solve_node_95 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_95 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028738621413153 w
  · exact solve_node_96 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271602721552671 w := by
      rw [opposite 8028738621413153 10271602721552671 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_113 w hm (extend h hn)

theorem solve_node_121 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_121 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_116 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_117 w hm (extend h hn)

theorem solve_node_123 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_123 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700409701927074 w
  · exact solve_leaf_119 w hm (extend h hp)
  · have hn : 0 ≤ eval 8599931641038750 w := by
      rw [opposite 9700409701927074 8599931641038750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_120 w hm (extend h hn)

theorem solve_node_122 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_122 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_118 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_123 w hm (extend h hn)

theorem solve_node_120 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_120 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9154499981744160 w
  · exact solve_node_121 w hm (extend h hp)
  · have hn : 0 ≤ eval 9145841361221664 w := by
      rw [opposite 9154499981744160 9145841361221664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_122 w hm (extend h hn)

theorem solve_node_126 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_126 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677388761168034 w
  · exact solve_leaf_122 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622952581797790 w := by
      rw [opposite 9677388761168034 8622952581797790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_123 w hm (extend h hn)

theorem solve_node_125 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_125 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8051066916161633 w
  · exact solve_leaf_121 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249274426804191 w := by
      rw [opposite 8051066916161633 10249274426804191 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_126 w hm (extend h hn)

theorem solve_node_127 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_127 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_124 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_125 w hm (extend h hn)

theorem solve_node_124 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_124 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285088442595 w
  · exact solve_node_125 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056254523229 w := by
      rw [opposite 8578285088442595 9722056254523229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_127 w hm (extend h hn)

theorem solve_node_119 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_119 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378909837474 w
  · exact solve_node_120 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962433128350 w := by
      rw [opposite 9699378909837474 8600962433128350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_124 w hm (extend h hn)

theorem solve_node_130 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_130 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_leaf_126 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_127 w hm (extend h hn)

theorem solve_node_131 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_131 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_128 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_129 w hm (extend h hn)

theorem solve_node_129 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_129 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_130 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_131 w hm (extend h hn)

theorem solve_node_133 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_133 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8007086618822753 w
  · exact solve_leaf_130 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293254724143071 w := by
      rw [opposite 8007086618822753 10293254724143071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_131 w hm (extend h hn)

theorem solve_node_134 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_134 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_132 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_133 w hm (extend h hn)

theorem solve_node_132 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_132 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285088442595 w
  · exact solve_node_133 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056254523229 w := by
      rw [opposite 8578285088442595 9722056254523229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_134 w hm (extend h hn)

theorem solve_node_128 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_128 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369058506914 w
  · exact solve_node_129 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972284458910 w := by
      rw [opposite 9721369058506914 8578972284458910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_132 w hm (extend h hn)

theorem solve_node_118 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_118 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_119 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_128 w hm (extend h hn)

theorem solve_node_94 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_94 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_node_95 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_118 w hm (extend h hn)

theorem solve_node_41 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_41 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006410160183078 w
  · exact solve_node_42 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293931182782746 w := by
      rw [opposite 8006410160183078 10293931182782746 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_94 w hm (extend h hn)

theorem solve_node_2 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_2 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050390541407713 w
  · exact solve_node_3 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249950801558111 w := by
      rw [opposite 8050390541407713 10249950801558111 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_41 w hm (extend h hn)

theorem solve_node_141 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_141 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478172014495076 w
  · exact solve_leaf_134 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822169328470748 w := by
      rw [opposite 7478172014495076 10822169328470748 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_135 w hm (extend h hn)

theorem solve_node_142 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_142 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628601919395 w
  · exact solve_leaf_136 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712741046429 w := by
      rw [opposite 8578628601919395 9721712741046429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_137 w hm (extend h hn)

theorem solve_node_140 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_140 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952144570275 w
  · exact solve_node_141 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389198395549 w := by
      rw [opposite 8577952144570275 9722389198395549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_142 w hm (extend h hn)

theorem solve_node_144 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_144 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8587085393303523 w
  · exact solve_leaf_139 w hm (extend h hp)
  · have hn : 0 ≤ eval 9713255949662301 w := by
      rw [opposite 8587085393303523 9713255949662301 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_140 w hm (extend h hn)

theorem solve_node_143 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_143 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032264225 w
  · exact solve_leaf_138 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310701599 w := by
      rw [opposite 8868628032264225 9431713310701599 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_144 w hm (extend h hn)

theorem solve_node_139 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_139 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_node_140 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_143 w hm (extend h hn)

theorem solve_node_148 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_148 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6862982508869799 w
  · exact solve_leaf_141 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437358834096025 w := by
      rw [opposite 6862982508869799 11437358834096025 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_142 w hm (extend h hn)

theorem solve_node_149 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_149 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006410160183078 w
  · exact solve_leaf_143 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293931182782746 w := by
      rw [opposite 8006410160183078 10293931182782746 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_144 w hm (extend h hn)

theorem solve_node_147 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_147 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434868174505956 w
  · exact solve_node_148 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865473168459868 w := by
      rw [opposite 7434868174505956 10865473168459868 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_149 w hm (extend h hn)

theorem solve_node_150 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_150 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_145 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_146 w hm (extend h hn)

theorem solve_node_146 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_146 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_node_147 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_150 w hm (extend h hn)

theorem solve_node_152 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_152 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6862982508869799 w
  · exact solve_leaf_147 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437358834096025 w := by
      rw [opposite 6862982508869799 11437358834096025 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_148 w hm (extend h hn)

theorem solve_node_154 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_154 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699722508490594 w
  · exact solve_leaf_149 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600618834475230 w := by
      rw [opposite 9699722508490594 8600618834475230 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_150 w hm (extend h hn)

theorem solve_node_155 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_155 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821160011134433 w
  · exact solve_leaf_151 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479181331831391 w := by
      rw [opposite 10821160011134433 7479181331831391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_152 w hm (extend h hn)

theorem solve_node_153 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_153 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10248941485511721 w
  · exact solve_node_154 w hm (extend h hp)
  · have hn : 0 ≤ eval 8051399857454103 w := by
      rw [opposite 10248941485511721 8051399857454103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_155 w hm (extend h hn)

theorem solve_node_151 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_151 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_node_152 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_153 w hm (extend h hn)

theorem solve_node_145 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_145 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_146 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_151 w hm (extend h hn)

theorem solve_node_138 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_138 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906962806208679 w
  · exact solve_node_139 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393378536757145 w := by
      rw [opposite 6906962806208679 11393378536757145 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_145 w hm (extend h hn)

theorem solve_node_161 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_161 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6862982508869799 w
  · exact solve_leaf_153 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437358834096025 w := by
      rw [opposite 6862982508869799 11437358834096025 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_154 w hm (extend h hn)

theorem solve_node_160 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_160 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_node_161 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_155 w hm (extend h hn)

theorem solve_node_163 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_163 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006410160183078 w
  · exact solve_leaf_156 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293931182782746 w := by
      rw [opposite 8006410160183078 10293931182782746 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_157 w hm (extend h hn)

theorem solve_node_162 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_162 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_163 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_158 w hm (extend h hn)

theorem solve_node_159 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_159 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434868174505956 w
  · exact solve_node_160 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865473168459868 w := by
      rw [opposite 7434868174505956 10865473168459868 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_162 w hm (extend h hn)

theorem solve_node_164 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_164 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_159 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_160 w hm (extend h hn)

theorem solve_node_158 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_158 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_node_159 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_164 w hm (extend h hn)

theorem solve_node_166 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_166 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_161 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_162 w hm (extend h hn)

theorem solve_node_168 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_168 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721390617145959 w
  · exact solve_leaf_163 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578950725819865 w := by
      rw [opposite 9721390617145959 8578950725819865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_164 w hm (extend h hn)

theorem solve_node_169 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_169 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285975778600 w
  · exact solve_leaf_165 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055367187224 w := by
      rw [opposite 8600285975778600 9700055367187224 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_166 w hm (extend h hn)

theorem solve_node_167 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_167 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271275314140196 w
  · exact solve_node_168 w hm (extend h hp)
  · have hn : 0 ≤ eval 8029066028825628 w := by
      rw [opposite 10271275314140196 8029066028825628 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_169 w hm (extend h hn)

theorem solve_node_165 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_165 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_166 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_167 w hm (extend h hn)

theorem solve_node_157 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_157 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150104099485601 w
  · exact solve_node_158 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150237243480223 w := by
      rw [opposite 9150104099485601 9150237243480223 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_165 w hm (extend h hn)

theorem solve_node_172 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_172 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_167 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_168 w hm (extend h hn)

theorem solve_node_174 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_174 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700409701927074 w
  · exact solve_leaf_170 w hm (extend h hp)
  · have hn : 0 ≤ eval 8599931641038750 w := by
      rw [opposite 9700409701927074 8599931641038750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_171 w hm (extend h hn)

theorem solve_node_173 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_173 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_169 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_174 w hm (extend h hn)

theorem solve_node_171 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_171 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9154499981744160 w
  · exact solve_node_172 w hm (extend h hp)
  · have hn : 0 ≤ eval 9145841361221664 w := by
      rw [opposite 9154499981744160 9145841361221664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_173 w hm (extend h hn)

theorem solve_node_177 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_177 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677388761168034 w
  · exact solve_leaf_173 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622952581797790 w := by
      rw [opposite 9677388761168034 8622952581797790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_174 w hm (extend h hn)

theorem solve_node_176 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_176 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8051066916161633 w
  · exact solve_leaf_172 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249274426804191 w := by
      rw [opposite 8051066916161633 10249274426804191 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_177 w hm (extend h hn)

theorem solve_node_178 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_178 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_175 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_176 w hm (extend h hn)

theorem solve_node_175 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_175 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285088442595 w
  · exact solve_node_176 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056254523229 w := by
      rw [opposite 8578285088442595 9722056254523229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_178 w hm (extend h hn)

theorem solve_node_170 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_170 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378909837474 w
  · exact solve_node_171 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962433128350 w := by
      rw [opposite 9699378909837474 8600962433128350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_175 w hm (extend h hn)

theorem solve_node_156 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_156 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_node_157 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_170 w hm (extend h hn)

theorem solve_node_137 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_137 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_node_138 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_156 w hm (extend h hn)

theorem solve_node_182 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_182 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_177 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_178 w hm (extend h hn)

theorem solve_node_184 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_184 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700409701927074 w
  · exact solve_leaf_180 w hm (extend h hp)
  · have hn : 0 ≤ eval 8599931641038750 w := by
      rw [opposite 9700409701927074 8599931641038750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_181 w hm (extend h hn)

theorem solve_node_183 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_183 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_179 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_184 w hm (extend h hn)

theorem solve_node_181 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_181 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9154499981744160 w
  · exact solve_node_182 w hm (extend h hp)
  · have hn : 0 ≤ eval 9145841361221664 w := by
      rw [opposite 9154499981744160 9145841361221664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_183 w hm (extend h hn)

theorem solve_node_187 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_187 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677388761168034 w
  · exact solve_leaf_183 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622952581797790 w := by
      rw [opposite 9677388761168034 8622952581797790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_184 w hm (extend h hn)

theorem solve_node_186 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_186 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8051066916161633 w
  · exact solve_leaf_182 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249274426804191 w := by
      rw [opposite 8051066916161633 10249274426804191 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_187 w hm (extend h hn)

theorem solve_node_188 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_188 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_185 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_186 w hm (extend h hn)

theorem solve_node_185 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_185 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285088442595 w
  · exact solve_node_186 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056254523229 w := by
      rw [opposite 8578285088442595 9722056254523229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_188 w hm (extend h hn)

theorem solve_node_180 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_180 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378909837474 w
  · exact solve_node_181 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962433128350 w := by
      rw [opposite 9699378909837474 8600962433128350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_185 w hm (extend h hn)

theorem solve_node_192 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_192 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_187 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_188 w hm (extend h hn)

theorem solve_node_194 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_194 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028389571475878 w
  · exact solve_leaf_190 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271951771489946 w := by
      rw [opposite 8028389571475878 10271951771489946 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_191 w hm (extend h hn)

theorem solve_node_193 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_193 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378909837474 w
  · exact solve_leaf_189 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962433128350 w := by
      rw [opposite 9699378909837474 8600962433128350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_194 w hm (extend h hn)

theorem solve_node_191 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_191 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_192 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_193 w hm (extend h hn)

theorem solve_node_196 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_196 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_192 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_193 w hm (extend h hn)

theorem solve_node_198 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_198 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378911127399 w
  · exact solve_leaf_194 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962431838425 w := by
      rw [opposite 9699378911127399 8600962431838425 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_195 w hm (extend h hn)

theorem solve_node_200 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_200 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050723400104353 w
  · exact solve_leaf_197 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249617942861471 w := by
      rw [opposite 8050723400104353 10249617942861471 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_198 w hm (extend h hn)

theorem solve_node_199 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_199 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699722508490594 w
  · exact solve_leaf_196 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600618834475230 w := by
      rw [opposite 9699722508490594 8600618834475230 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_200 w hm (extend h hn)

theorem solve_node_197 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_197 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150101952010273 w
  · exact solve_node_198 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150239390955551 w := by
      rw [opposite 9150101952010273 9150239390955551 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_199 w hm (extend h hn)

theorem solve_node_195 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_195 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_196 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_197 w hm (extend h hn)

theorem solve_node_190 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_190 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577597811120365 w
  · exact solve_node_191 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722743531845459 w := by
      rw [opposite 8577597811120365 9722743531845459 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_195 w hm (extend h hn)

theorem solve_node_203 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_203 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378909837474 w
  · exact solve_leaf_199 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962433128350 w := by
      rw [opposite 9699378909837474 8600962433128350 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_200 w hm (extend h hn)

theorem solve_node_204 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_204 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9712985366722401 w
  · exact solve_leaf_201 w hm (extend h hp)
  · have hn : 0 ≤ eval 8587355976243423 w := by
      rw [opposite 9712985366722401 8587355976243423 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_202 w hm (extend h hn)

theorem solve_node_202 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_202 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378911127399 w
  · exact solve_node_203 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962431838425 w := by
      rw [opposite 9699378911127399 8600962431838425 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_204 w hm (extend h hn)

theorem solve_node_206 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_206 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_204 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_205 w hm (extend h hn)

theorem solve_node_205 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_205 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374512371239 w
  · exact solve_leaf_203 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966830594585 w := by
      rw [opposite 9721374512371239 8578966830594585 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_206 w hm (extend h hn)

theorem solve_node_201 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_201 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9431578019231649 w
  · exact solve_node_202 w hm (extend h hp)
  · have hn : 0 ≤ eval 8868763323734175 w := by
      rw [opposite 9431578019231649 8868763323734175 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_205 w hm (extend h hn)

theorem solve_node_189 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_189 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821160011134433 w
  · exact solve_node_190 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479181331831391 w := by
      rw [opposite 10821160011134433 7479181331831391 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_201 w hm (extend h hn)

theorem solve_node_179 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_179 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_180 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_189 w hm (extend h hn)

theorem solve_node_136 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_136 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025747937 w
  · exact solve_node_137 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217887 w := by
      rw [opposite 9150103025747937 9150238317217887 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_179 w hm (extend h hn)

theorem solve_node_211 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_211 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478172014495076 w
  · exact solve_leaf_206 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822169328470748 w := by
      rw [opposite 7478172014495076 10822169328470748 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_207 w hm (extend h hn)

theorem solve_node_212 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_212 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628601919395 w
  · exact solve_leaf_208 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712741046429 w := by
      rw [opposite 8578628601919395 9721712741046429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_209 w hm (extend h hn)

theorem solve_node_210 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_210 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952144570275 w
  · exact solve_node_211 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389198395549 w := by
      rw [opposite 8577952144570275 9722389198395549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_212 w hm (extend h hn)

theorem solve_node_216 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_216 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006410160183078 w
  · exact solve_leaf_211 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293931182782746 w := by
      rw [opposite 8006410160183078 10293931182782746 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_212 w hm (extend h hn)

theorem solve_node_215 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_215 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7434868174505956 w
  · exact solve_leaf_210 w hm (extend h hp)
  · have hn : 0 ≤ eval 10865473168459868 w := by
      rw [opposite 7434868174505956 10865473168459868 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_216 w hm (extend h hn)

theorem solve_node_217 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_217 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_213 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_214 w hm (extend h hn)

theorem solve_node_214 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_214 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290457130915 w
  · exact solve_node_215 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050885834909 w := by
      rw [opposite 8578290457130915 9722050885834909 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_217 w hm (extend h hn)

theorem solve_node_220 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_220 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10292921782850601 w
  · exact solve_leaf_216 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007419560115223 w := by
      rw [opposite 10292921782850601 8007419560115223 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_217 w hm (extend h hn)

theorem solve_node_219 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_219 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_leaf_215 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_220 w hm (extend h hn)

theorem solve_node_221 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_221 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006743102765473 w
  · exact solve_leaf_218 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293598240200351 w := by
      rw [opposite 8006743102765473 10293598240200351 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_219 w hm (extend h hn)

theorem solve_node_218 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_218 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025747937 w
  · exact solve_node_219 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217887 w := by
      rw [opposite 9150103025747937 9150238317217887 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_221 w hm (extend h hn)

theorem solve_node_213 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_213 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_214 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_218 w hm (extend h hn)

theorem solve_node_209 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_209 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6862982508869799 w
  · exact solve_node_210 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437358834096025 w := by
      rw [opposite 6862982508869799 11437358834096025 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_213 w hm (extend h hn)

theorem solve_node_224 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_224 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_leaf_220 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_221 w hm (extend h hn)

theorem solve_node_225 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_225 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_222 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_223 w hm (extend h hn)

theorem solve_node_223 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_223 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_224 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_225 w hm (extend h hn)

theorem solve_node_228 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_228 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8007086618822753 w
  · exact solve_leaf_224 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293254724143071 w := by
      rw [opposite 8007086618822753 10293254724143071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_225 w hm (extend h hn)

theorem solve_node_227 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_227 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_228 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_226 w hm (extend h hn)

theorem solve_node_230 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_230 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170688002080 w
  · exact solve_leaf_227 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170654963744 w := by
      rw [opposite 9150170688002080 9150170654963744 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_228 w hm (extend h hn)

theorem solve_node_231 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_231 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006743102765473 w
  · exact solve_leaf_229 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293598240200351 w := by
      rw [opposite 8006743102765473 10293598240200351 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_230 w hm (extend h hn)

theorem solve_node_229 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_229 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712657160034 w
  · exact solve_node_230 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628685805790 w := by
      rw [opposite 9721712657160034 8578628685805790 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_231 w hm (extend h hn)

theorem solve_node_226 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_226 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285088442595 w
  · exact solve_node_227 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056254523229 w := by
      rw [opposite 8578285088442595 9722056254523229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_229 w hm (extend h hn)

theorem solve_node_222 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_222 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369058506914 w
  · exact solve_node_223 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972284458910 w := by
      rw [opposite 9721369058506914 8578972284458910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_226 w hm (extend h hn)

theorem solve_node_208 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_208 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_node_209 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_222 w hm (extend h hn)

theorem solve_node_235 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_235 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478172014495076 w
  · exact solve_leaf_231 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822169328470748 w := by
      rw [opposite 7478172014495076 10822169328470748 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_232 w hm (extend h hn)

theorem solve_node_237 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_237 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628601919395 w
  · exact solve_leaf_233 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712741046429 w := by
      rw [opposite 8578628601919395 9721712741046429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_234 w hm (extend h hn)

theorem solve_node_238 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_238 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864230002530337 w
  · exact solve_leaf_235 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436111340435487 w := by
      rw [opposite 8864230002530337 9436111340435487 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_236 w hm (extend h hn)

theorem solve_node_236 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_236 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_node_237 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_238 w hm (extend h hn)

theorem solve_node_234 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_234 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952144570275 w
  · exact solve_node_235 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389198395549 w := by
      rw [opposite 8577952144570275 9722389198395549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_236 w hm (extend h hn)

theorem solve_node_240 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_240 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435976048965537 w
  · exact solve_leaf_237 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864365294000287 w := by
      rw [opposite 9435976048965537 8864365294000287 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_238 w hm (extend h hn)

theorem solve_node_241 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_241 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_239 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_240 w hm (extend h hn)

theorem solve_node_239 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_239 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374512371239 w
  · exact solve_node_240 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966830594585 w := by
      rw [opposite 9721374512371239 8578966830594585 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_241 w hm (extend h hn)

theorem solve_node_233 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_233 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025747937 w
  · exact solve_node_234 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217887 w := by
      rw [opposite 9150103025747937 9150238317217887 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_239 w hm (extend h hn)

theorem solve_node_246 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_246 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369058506914 w
  · exact solve_leaf_243 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972284458910 w := by
      rw [opposite 9721369058506914 8578972284458910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_244 w hm (extend h hn)

theorem solve_node_245 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_245 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8007086618822753 w
  · exact solve_leaf_242 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293254724143071 w := by
      rw [opposite 8007086618822753 10293254724143071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_246 w hm (extend h hn)

theorem solve_node_244 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_244 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_leaf_241 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_245 w hm (extend h hn)

theorem solve_node_248 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_248 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_246 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_247 w hm (extend h hn)

theorem solve_node_247 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_247 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_leaf_245 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_248 w hm (extend h hn)

theorem solve_node_243 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_243 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_node_244 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_247 w hm (extend h hn)

theorem solve_node_251 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_251 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721781426190177 w
  · exact solve_leaf_249 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578559916775647 w := by
      rw [opposite 9721781426190177 8578559916775647 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_250 w hm (extend h hn)

theorem solve_node_250 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_250 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025747937 w
  · exact solve_leaf_248 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217887 w := by
      rw [opposite 9150103025747937 9150238317217887 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_251 w hm (extend h hn)

theorem solve_node_253 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_253 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_252 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_253 w hm (extend h hn)

theorem solve_node_252 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_252 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374512371239 w
  · exact solve_leaf_251 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966830594585 w := by
      rw [opposite 9721374512371239 8578966830594585 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_253 w hm (extend h hn)

theorem solve_node_249 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_249 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435976048965537 w
  · exact solve_node_250 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864365294000287 w := by
      rw [opposite 9435976048965537 8864365294000287 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_252 w hm (extend h hn)

theorem solve_node_242 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_242 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_243 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_249 w hm (extend h hn)

theorem solve_node_232 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_232 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578289333835747 w
  · exact solve_node_233 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722052009130077 w := by
      rw [opposite 8578289333835747 9722052009130077 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_242 w hm (extend h hn)

theorem solve_node_207 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_207 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865140308473313 w
  · exact solve_node_208 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435201034492511 w := by
      rw [opposite 10865140308473313 7435201034492511 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_232 w hm (extend h hn)

theorem solve_node_135 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_135 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_136 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_207 w hm (extend h hn)

theorem solve_node_1 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_1 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600280607090275 w
  · exact solve_node_2 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700060735875549 w := by
      rw [opposite 8600280607090275 9700060735875549 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_135 w hm (extend h hn)

theorem solve_node_261 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_261 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478172014495076 w
  · exact solve_leaf_254 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822169328470748 w := by
      rw [opposite 7478172014495076 10822169328470748 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_255 w hm (extend h hn)

theorem solve_node_263 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_263 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032522210 w
  · exact solve_leaf_256 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310443614 w := by
      rw [opposite 8868628032522210 9431713310443614 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_257 w hm (extend h hn)

theorem solve_node_264 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_264 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864230002788322 w
  · exact solve_leaf_258 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436111340177502 w := by
      rw [opposite 8864230002788322 9436111340177502 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_259 w hm (extend h hn)

theorem solve_node_262 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_262 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_263 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_264 w hm (extend h hn)

theorem solve_node_260 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_260 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8577952145860200 w
  · exact solve_node_261 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722389197105624 w := by
      rw [opposite 8577952145860200 9722389197105624 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_262 w hm (extend h hn)

theorem solve_node_266 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_266 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032006240 w
  · exact solve_leaf_261 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310959584 w := by
      rw [opposite 8868628032006240 9431713310959584 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_262 w hm (extend h hn)

theorem solve_node_265 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_265 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032264225 w
  · exact solve_leaf_260 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310701599 w := by
      rw [opposite 8868628032264225 9431713310701599 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_266 w hm (extend h hn)

theorem solve_node_259 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_259 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8587085393303523 w
  · exact solve_node_260 w hm (extend h hp)
  · have hn : 0 ≤ eval 9713255949662301 w := by
      rw [opposite 8587085393303523 9713255949662301 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_265 w hm (extend h hn)

theorem solve_node_270 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_270 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032006240 w
  · exact solve_leaf_264 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310959584 w := by
      rw [opposite 8868628032006240 9431713310959584 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_265 w hm (extend h hn)

theorem solve_node_269 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_269 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032264225 w
  · exact solve_leaf_263 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310701599 w := by
      rw [opposite 8868628032264225 9431713310701599 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_270 w hm (extend h hn)

theorem solve_node_271 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_271 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_266 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_267 w hm (extend h hn)

theorem solve_node_268 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_268 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_269 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_271 w hm (extend h hn)

theorem solve_node_275 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_275 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8006410160183078 w
  · exact solve_leaf_268 w hm (extend h hp)
  · have hn : 0 ≤ eval 10293931182782746 w := by
      rw [opposite 8006410160183078 10293931182782746 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_269 w hm (extend h hn)

theorem solve_node_276 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_276 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_270 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_271 w hm (extend h hn)

theorem solve_node_274 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_274 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864230002530337 w
  · exact solve_node_275 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436111340435487 w := by
      rw [opposite 8864230002530337 9436111340435487 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_276 w hm (extend h hn)

theorem solve_node_273 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_273 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864230002272352 w
  · exact solve_node_274 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436111340693472 w := by
      rw [opposite 8864230002272352 9436111340693472 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_272 w hm (extend h hn)

theorem solve_node_277 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_277 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_273 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_274 w hm (extend h hn)

theorem solve_node_272 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_272 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_273 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_277 w hm (extend h hn)

theorem solve_node_267 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_267 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_268 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_272 w hm (extend h hn)

theorem solve_node_258 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_258 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578289333835747 w
  · exact solve_node_259 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722052009130077 w := by
      rw [opposite 8578289333835747 9722052009130077 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_267 w hm (extend h hn)

theorem solve_node_281 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_281 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868628032006240 w
  · exact solve_leaf_275 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431713310959584 w := by
      rw [opposite 8868628032006240 9431713310959584 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_276 w hm (extend h hn)

theorem solve_node_282 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_282 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864230002272352 w
  · exact solve_leaf_277 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436111340693472 w := by
      rw [opposite 8864230002272352 9436111340693472 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_278 w hm (extend h hn)

theorem solve_node_280 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_280 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_281 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_282 w hm (extend h hn)

theorem solve_node_284 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_284 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050401276204513 w
  · exact solve_leaf_280 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249940066761311 w := by
      rw [opposite 8050401276204513 10249940066761311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_281 w hm (extend h hn)

theorem solve_node_283 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_283 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700055369767074 w
  · exact solve_leaf_279 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600285973198750 w := by
      rw [opposite 9700055369767074 8600285973198750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_284 w hm (extend h hn)

theorem solve_node_279 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_279 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_node_280 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_283 w hm (extend h hn)

theorem solve_node_289 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_289 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600285974488675 w
  · exact solve_leaf_282 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700055368477149 w := by
      rw [opposite 8600285974488675 9700055368477149 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_283 w hm (extend h hn)

theorem solve_node_290 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_290 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600280607090595 w
  · exact solve_leaf_284 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700060735875229 w := by
      rw [opposite 8600280607090595 9700060735875229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_285 w hm (extend h hn)

theorem solve_node_288 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_288 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_node_289 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_290 w hm (extend h hn)

theorem solve_node_287 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_287 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_288 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_286 w hm (extend h hn)

theorem solve_node_291 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_291 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_287 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_288 w hm (extend h hn)

theorem solve_node_286 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_286 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_287 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_291 w hm (extend h hn)

theorem solve_node_293 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_293 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8050401276204513 w
  · exact solve_leaf_290 w hm (extend h hp)
  · have hn : 0 ≤ eval 10249940066761311 w := by
      rw [opposite 8050401276204513 10249940066761311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_291 w hm (extend h hn)

theorem solve_node_292 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_292 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700055369767074 w
  · exact solve_leaf_289 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600285973198750 w := by
      rw [opposite 9700055369767074 8600285973198750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_293 w hm (extend h hn)

theorem solve_node_285 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_285 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314343141025634 w
  · exact solve_node_286 w hm (extend h hp)
  · have hn : 0 ≤ eval 9985998201940190 w := by
      rw [opposite 8314343141025634 9985998201940190 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_292 w hm (extend h hn)

theorem solve_node_278 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_278 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_node_279 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_285 w hm (extend h hn)

theorem solve_node_257 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_257 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8028400308852518 w
  · exact solve_node_258 w hm (extend h hp)
  · have hn : 0 ≤ eval 10271941034113306 w := by
      rw [opposite 8028400308852518 10271941034113306 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_278 w hm (extend h hn)

theorem solve_node_298 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_298 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_292 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_293 w hm (extend h hn)

theorem solve_node_300 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_300 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700409701927074 w
  · exact solve_leaf_295 w hm (extend h hp)
  · have hn : 0 ≤ eval 8599931641038750 w := by
      rw [opposite 9700409701927074 8599931641038750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_296 w hm (extend h hn)

theorem solve_node_299 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_299 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_294 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_300 w hm (extend h hn)

theorem solve_node_297 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_297 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9154499981744160 w
  · exact solve_node_298 w hm (extend h hp)
  · have hn : 0 ≤ eval 9145841361221664 w := by
      rw [opposite 9154499981744160 9145841361221664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_299 w hm (extend h hn)

theorem solve_node_303 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_303 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123356276513 w
  · exact solve_leaf_297 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886217986689311 w := by
      rw [opposite 9414123356276513 8886217986689311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_298 w hm (extend h hn)

theorem solve_node_304 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_304 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_299 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_300 w hm (extend h hn)

theorem solve_node_302 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_302 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_303 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_304 w hm (extend h hn)

theorem solve_node_301 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_301 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628687095715 w
  · exact solve_node_302 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712655870109 w := by
      rw [opposite 8578628687095715 9721712655870109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_301 w hm (extend h hn)

theorem solve_node_296 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_296 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374612273121 w
  · exact solve_node_297 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966730692703 w := by
      rw [opposite 9141374612273121 9158966730692703 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_301 w hm (extend h hn)

theorem solve_node_307 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_307 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6907295751370914 w
  · exact solve_leaf_302 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393045591594910 w := by
      rw [opposite 6907295751370914 11393045591594910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_303 w hm (extend h hn)

theorem solve_node_306 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_306 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_node_307 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_304 w hm (extend h hn)

theorem solve_node_308 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_308 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_305 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_306 w hm (extend h hn)

theorem solve_node_305 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_305 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_node_306 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_308 w hm (extend h hn)

theorem solve_node_295 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_295 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_296 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_305 w hm (extend h hn)

theorem solve_node_311 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_311 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_307 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_308 w hm (extend h hn)

theorem solve_node_315 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_315 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123356276513 w
  · exact solve_leaf_309 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886217986689311 w := by
      rw [opposite 9414123356276513 8886217986689311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_310 w hm (extend h hn)

theorem solve_node_316 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_316 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_311 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_312 w hm (extend h hn)

theorem solve_node_314 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_314 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_315 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_316 w hm (extend h hn)

theorem solve_node_313 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_313 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628687095715 w
  · exact solve_node_314 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712655870109 w := by
      rw [opposite 8578628687095715 9721712655870109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_313 w hm (extend h hn)

theorem solve_node_317 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_317 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_314 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_315 w hm (extend h hn)

theorem solve_node_312 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_312 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_313 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_317 w hm (extend h hn)

theorem solve_node_310 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_310 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374612273121 w
  · exact solve_node_311 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966730692703 w := by
      rw [opposite 9141374612273121 9158966730692703 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_312 w hm (extend h hn)

theorem solve_node_320 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_320 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_316 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_317 w hm (extend h hn)

theorem solve_node_321 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_321 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_318 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_319 w hm (extend h hn)

theorem solve_node_319 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_319 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_320 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_321 w hm (extend h hn)

theorem solve_node_323 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_323 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_320 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_321 w hm (extend h hn)

theorem solve_node_324 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_324 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_322 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_323 w hm (extend h hn)

theorem solve_node_322 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_322 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_323 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_324 w hm (extend h hn)

theorem solve_node_318 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_318 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_319 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_322 w hm (extend h hn)

theorem solve_node_309 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_309 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_310 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_318 w hm (extend h hn)

theorem solve_node_294 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_294 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906619294021794 w
  · exact solve_node_295 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393722048944030 w := by
      rw [opposite 6906619294021794 11393722048944030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_309 w hm (extend h hn)

theorem solve_node_256 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_256 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578295825819235 w
  · exact solve_node_257 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722045517146589 w := by
      rw [opposite 8578295825819235 9722045517146589 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_294 w hm (extend h hn)

theorem solve_node_330 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_330 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_324 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_325 w hm (extend h hn)

theorem solve_node_332 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_332 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9700409701927074 w
  · exact solve_leaf_327 w hm (extend h hp)
  · have hn : 0 ≤ eval 8599931641038750 w := by
      rw [opposite 9700409701927074 8599931641038750 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_328 w hm (extend h hn)

theorem solve_node_331 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_331 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_326 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_332 w hm (extend h hn)

theorem solve_node_329 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_329 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9154499981744160 w
  · exact solve_node_330 w hm (extend h hp)
  · have hn : 0 ≤ eval 9145841361221664 w := by
      rw [opposite 9154499981744160 9145841361221664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_331 w hm (extend h hn)

theorem solve_node_335 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_335 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123356276513 w
  · exact solve_leaf_329 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886217986689311 w := by
      rw [opposite 9414123356276513 8886217986689311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_330 w hm (extend h hn)

theorem solve_node_336 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_336 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_331 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_332 w hm (extend h hn)

theorem solve_node_334 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_334 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_335 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_336 w hm (extend h hn)

theorem solve_node_333 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_333 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628687095715 w
  · exact solve_node_334 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712655870109 w := by
      rw [opposite 8578628687095715 9721712655870109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_333 w hm (extend h hn)

theorem solve_node_328 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_328 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374612273121 w
  · exact solve_node_329 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966730692703 w := by
      rw [opposite 9141374612273121 9158966730692703 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_333 w hm (extend h hn)

theorem solve_node_339 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_339 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6907295751370914 w
  · exact solve_leaf_334 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393045591594910 w := by
      rw [opposite 6907295751370914 11393045591594910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_335 w hm (extend h hn)

theorem solve_node_338 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_338 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_node_339 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_336 w hm (extend h hn)

theorem solve_node_340 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_340 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_337 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_338 w hm (extend h hn)

theorem solve_node_337 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_337 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_node_338 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_340 w hm (extend h hn)

theorem solve_node_327 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_327 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_328 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_337 w hm (extend h hn)

theorem solve_node_343 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_343 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9765349355845794 w
  · exact solve_leaf_339 w hm (extend h hp)
  · have hn : 0 ≤ eval 8534991987120030 w := by
      rw [opposite 9765349355845794 8534991987120030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_340 w hm (extend h hn)

theorem solve_node_347 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_347 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123356276513 w
  · exact solve_leaf_341 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886217986689311 w := by
      rw [opposite 9414123356276513 8886217986689311 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_342 w hm (extend h hn)

theorem solve_node_348 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_348 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_343 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_344 w hm (extend h hn)

theorem solve_node_346 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_346 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_347 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_348 w hm (extend h hn)

theorem solve_node_345 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_345 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628687095715 w
  · exact solve_node_346 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712655870109 w := by
      rw [opposite 8578628687095715 9721712655870109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_345 w hm (extend h hn)

theorem solve_node_349 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_349 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_leaf_346 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_347 w hm (extend h hn)

theorem solve_node_344 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_344 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075957184359 w
  · exact solve_node_345 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265385781465 w := by
      rw [opposite 9678075957184359 8622265385781465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_349 w hm (extend h hn)

theorem solve_node_342 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_342 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374612273121 w
  · exact solve_node_343 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966730692703 w := by
      rw [opposite 9141374612273121 9158966730692703 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_344 w hm (extend h hn)

theorem solve_node_352 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_352 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_348 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_349 w hm (extend h hn)

theorem solve_node_353 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_353 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_350 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_351 w hm (extend h hn)

theorem solve_node_351 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_351 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_352 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_353 w hm (extend h hn)

theorem solve_node_355 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_355 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_352 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_353 w hm (extend h hn)

theorem solve_node_356 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_356 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_354 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_355 w hm (extend h hn)

theorem solve_node_354 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_354 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_355 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_356 w hm (extend h hn)

theorem solve_node_350 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_350 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_351 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_354 w hm (extend h hn)

theorem solve_node_341 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_341 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_342 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_350 w hm (extend h hn)

theorem solve_node_326 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_326 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906619294021794 w
  · exact solve_node_327 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393722048944030 w := by
      rw [opposite 6906619294021794 11393722048944030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_341 w hm (extend h hn)

theorem solve_node_363 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_363 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10248587152061811 w
  · exact solve_leaf_357 w hm (extend h hp)
  · have hn : 0 ≤ eval 8051754190904013 w := by
      rw [opposite 10248587152061811 8051754190904013 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_358 w hm (extend h hn)

theorem solve_node_362 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_362 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378912417324 w
  · exact solve_leaf_356 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962430548500 w := by
      rw [opposite 9699378912417324 8600962430548500 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_363 w hm (extend h hn)

theorem solve_node_364 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_364 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150034306533346 w
  · exact solve_leaf_359 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150307036432478 w := by
      rw [opposite 9150034306533346 9150307036432478 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_360 w hm (extend h hn)

theorem solve_node_361 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_361 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9985321744590440 w
  · exact solve_node_362 w hm (extend h hp)
  · have hn : 0 ≤ eval 8315019598375384 w := by
      rw [opposite 9985321744590440 8315019598375384 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_364 w hm (extend h hn)

theorem solve_node_368 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_368 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9431578019489634 w
  · exact solve_leaf_361 w hm (extend h hp)
  · have hn : 0 ≤ eval 8868763323476190 w := by
      rw [opposite 9431578019489634 8868763323476190 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_362 w hm (extend h hn)

theorem solve_node_367 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_367 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9431578019231649 w
  · exact solve_node_368 w hm (extend h hp)
  · have hn : 0 ≤ eval 8868763323734175 w := by
      rw [opposite 9431578019231649 8868763323734175 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_363 w hm (extend h hn)

theorem solve_node_370 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_370 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271264576763556 w
  · exact solve_leaf_364 w hm (extend h hp)
  · have hn : 0 ≤ eval 8029076766202268 w := by
      rw [opposite 10271264576763556 8029076766202268 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_365 w hm (extend h hn)

theorem solve_node_369 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_369 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600280607090595 w
  · exact solve_node_370 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700060735875229 w := by
      rw [opposite 8600280607090595 9700060735875229 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_366 w hm (extend h hn)

theorem solve_node_366 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_366 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_node_367 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_369 w hm (extend h hn)

theorem solve_node_371 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_371 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8868763323992160 w
  · exact solve_leaf_367 w hm (extend h hp)
  · have hn : 0 ≤ eval 9431578018973664 w := by
      rw [opposite 8868763323992160 9431578018973664 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_368 w hm (extend h hn)

theorem solve_node_365 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_365 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9712985366722401 w
  · exact solve_node_366 w hm (extend h hp)
  · have hn : 0 ≤ eval 8587355976243423 w := by
      rw [opposite 9712985366722401 8587355976243423 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_371 w hm (extend h hn)

theorem solve_node_360 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_360 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699378911127399 w
  · exact solve_node_361 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600962431838425 w := by
      rw [opposite 9699378911127399 8600962431838425 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_365 w hm (extend h hn)

theorem solve_node_375 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_375 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9436113504945953 w
  · exact solve_leaf_370 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864227838019871 w := by
      rw [opposite 9436113504945953 8864227838019871 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_371 w hm (extend h hn)

theorem solve_node_376 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_376 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293254725432996 w
  · exact solve_leaf_372 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007086617532828 w := by
      rw [opposite 10293254725432996 8007086617532828 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_373 w hm (extend h hn)

theorem solve_node_374 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_374 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435976048965537 w
  · exact solve_node_375 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864365294000287 w := by
      rw [opposite 9435976048965537 8864365294000287 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_376 w hm (extend h hn)

theorem solve_node_373 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_373 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435976049223522 w
  · exact solve_leaf_369 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864365293742302 w := by
      rw [opposite 9435976049223522 8864365293742302 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_374 w hm (extend h hn)

theorem solve_node_377 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_377 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8864365294258272 w
  · exact solve_leaf_374 w hm (extend h hp)
  · have hn : 0 ≤ eval 9435976048707552 w := by
      rw [opposite 8864365294258272 9435976048707552 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_375 w hm (extend h hn)

theorem solve_node_372 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_372 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721781426190177 w
  · exact solve_node_373 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578559916775647 w := by
      rw [opposite 9721781426190177 8578559916775647 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_377 w hm (extend h hn)

theorem solve_node_359 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_359 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772641749024 w
  · exact solve_node_360 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568701216800 w := by
      rw [opposite 9145772641749024 9154568701216800 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_372 w hm (extend h hn)

theorem solve_node_380 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_380 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_376 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_377 w hm (extend h hn)

theorem solve_node_379 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_379 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722050968430434 w
  · exact solve_node_380 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578290374535390 w := by
      rw [opposite 9722050968430434 8578290374535390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_378 w hm (extend h hn)

theorem solve_node_382 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_382 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_379 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_380 w hm (extend h hn)

theorem solve_node_383 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_383 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_381 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_382 w hm (extend h hn)

theorem solve_node_381 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_381 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374511081314 w
  · exact solve_node_382 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966831884510 w := by
      rw [opposite 9721374511081314 8578966831884510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_383 w hm (extend h hn)

theorem solve_node_378 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_378 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_379 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_381 w hm (extend h hn)

theorem solve_node_358 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_358 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374512371239 w
  · exact solve_node_359 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966830594585 w := by
      rw [opposite 9721374512371239 8578966830594585 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_378 w hm (extend h hn)

theorem solve_node_387 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_387 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_383 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_384 w hm (extend h hn)

theorem solve_node_388 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_388 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293249272858596 w
  · exact solve_leaf_385 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007092070107228 w := by
      rw [opposite 10293249272858596 8007092070107228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_386 w hm (extend h hn)

theorem solve_node_386 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_386 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_node_387 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_388 w hm (extend h hn)

theorem solve_node_390 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_390 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_387 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_388 w hm (extend h hn)

theorem solve_node_389 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_389 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722050968430434 w
  · exact solve_node_390 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578290374535390 w := by
      rw [opposite 9722050968430434 8578290374535390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_389 w hm (extend h hn)

theorem solve_node_385 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_385 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865134938494753 w
  · exact solve_node_386 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435206404471071 w := by
      rw [opposite 10865134938494753 7435206404471071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_389 w hm (extend h hn)

theorem solve_node_393 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_393 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_390 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_391 w hm (extend h hn)

theorem solve_node_394 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_394 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293249272858596 w
  · exact solve_leaf_392 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007092070107228 w := by
      rw [opposite 10293249272858596 8007092070107228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_393 w hm (extend h hn)

theorem solve_node_392 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_392 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_node_393 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_394 w hm (extend h hn)

theorem solve_node_396 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_396 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_394 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_395 w hm (extend h hn)

theorem solve_node_397 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_397 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_396 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_397 w hm (extend h hn)

theorem solve_node_395 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_395 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374511081314 w
  · exact solve_node_396 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966831884510 w := by
      rw [opposite 9721374511081314 8578966831884510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_397 w hm (extend h hn)

theorem solve_node_391 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_391 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865134938494753 w
  · exact solve_node_392 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435206404471071 w := by
      rw [opposite 10865134938494753 7435206404471071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_395 w hm (extend h hn)

theorem solve_node_384 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_384 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_385 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_391 w hm (extend h hn)

theorem solve_node_357 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_357 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578290458421155 w
  · exact solve_node_358 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722050884544669 w := by
      rw [opposite 8578290458421155 9722050884544669 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_384 w hm (extend h hn)

theorem solve_node_325 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_325 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_326 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_357 w hm (extend h hn)

theorem solve_node_255 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_255 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025747937 w
  · exact solve_node_256 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217887 w := by
      rw [opposite 9150103025747937 9150238317217887 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_325 w hm (extend h hn)

theorem solve_node_403 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_403 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_398 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_399 w hm (extend h hn)

theorem solve_node_404 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_404 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_400 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_401 w hm (extend h hn)

theorem solve_node_402 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_402 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_node_403 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_404 w hm (extend h hn)

theorem solve_node_407 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_407 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906619294021794 w
  · exact solve_leaf_403 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393722048944030 w := by
      rw [opposite 6906619294021794 11393722048944030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_404 w hm (extend h hn)

theorem solve_node_406 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_406 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_402 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_407 w hm (extend h hn)

theorem solve_node_408 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_408 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_405 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_406 w hm (extend h hn)

theorem solve_node_405 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_405 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_406 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_408 w hm (extend h hn)

theorem solve_node_401 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_401 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6907295751370914 w
  · exact solve_node_402 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393045591594910 w := by
      rw [opposite 6907295751370914 11393045591594910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_405 w hm (extend h hn)

theorem solve_node_411 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_411 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_407 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_408 w hm (extend h hn)

theorem solve_node_414 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_414 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249274344208361 w
  · exact solve_leaf_410 w hm (extend h hp)
  · have hn : 0 ≤ eval 8051066998757463 w := by
      rw [opposite 10249274344208361 8051066998757463 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_411 w hm (extend h hn)

theorem solve_node_413 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_413 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150033232795617 w
  · exact solve_leaf_409 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150308110170207 w := by
      rw [opposite 9150033232795617 9150308110170207 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_414 w hm (extend h hn)

theorem solve_node_415 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_415 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7477817682335721 w
  · exact solve_leaf_412 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822523660630103 w := by
      rw [opposite 7477817682335721 10822523660630103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_413 w hm (extend h hn)

theorem solve_node_412 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_412 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7478494139684841 w
  · exact solve_node_413 w hm (extend h hp)
  · have hn : 0 ≤ eval 10821847203280983 w := by
      rw [opposite 7478494139684841 10821847203280983 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_415 w hm (extend h hn)

theorem solve_node_410 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_410 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_411 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_412 w hm (extend h hn)

theorem solve_node_417 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_417 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_414 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_415 w hm (extend h hn)

theorem solve_node_420 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_420 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293249272858596 w
  · exact solve_leaf_416 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007092070107228 w := by
      rw [opposite 10293249272858596 8007092070107228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_417 w hm (extend h hn)

theorem solve_node_421 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_421 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_418 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_419 w hm (extend h hn)

theorem solve_node_419 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_419 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865134938494753 w
  · exact solve_node_420 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435206404471071 w := by
      rw [opposite 10865134938494753 7435206404471071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_421 w hm (extend h hn)

theorem solve_node_423 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_423 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_420 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_421 w hm (extend h hn)

theorem solve_node_424 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_424 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249956170246116 w
  · exact solve_leaf_422 w hm (extend h hp)
  · have hn : 0 ≤ eval 8050385172719708 w := by
      rw [opposite 10249956170246116 8050385172719708 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_423 w hm (extend h hn)

theorem solve_node_422 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_422 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070504609959 w
  · exact solve_node_423 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270838355865 w := by
      rw [opposite 9678070504609959 8622270838355865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_424 w hm (extend h hn)

theorem solve_node_418 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_418 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_419 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_422 w hm (extend h hn)

theorem solve_node_416 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_416 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_node_417 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_418 w hm (extend h hn)

theorem solve_node_409 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_409 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8599937009727395 w
  · exact solve_node_410 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700404333238429 w := by
      rw [opposite 8599937009727395 9700404333238429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_416 w hm (extend h hn)

theorem solve_node_400 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_400 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_401 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_409 w hm (extend h hn)

theorem solve_node_430 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_430 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_leaf_424 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_425 w hm (extend h hn)

theorem solve_node_431 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_431 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293249272858596 w
  · exact solve_leaf_426 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007092070107228 w := by
      rw [opposite 10293249272858596 8007092070107228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_427 w hm (extend h hn)

theorem solve_node_429 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_429 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_node_430 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_431 w hm (extend h hn)

theorem solve_node_432 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_432 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249956170246116 w
  · exact solve_leaf_428 w hm (extend h hp)
  · have hn : 0 ≤ eval 8050385172719708 w := by
      rw [opposite 10249956170246116 8050385172719708 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_429 w hm (extend h hn)

theorem solve_node_428 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_428 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_429 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_432 w hm (extend h hn)

theorem solve_node_435 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_435 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_430 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_431 w hm (extend h hn)

theorem solve_node_434 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_434 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722050968430434 w
  · exact solve_node_435 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578290374535390 w := by
      rw [opposite 9722050968430434 8578290374535390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_432 w hm (extend h hn)

theorem solve_node_436 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_436 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249956170246116 w
  · exact solve_leaf_433 w hm (extend h hp)
  · have hn : 0 ≤ eval 8050385172719708 w := by
      rw [opposite 10249956170246116 8050385172719708 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_434 w hm (extend h hn)

theorem solve_node_433 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_433 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070504609959 w
  · exact solve_node_434 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270838355865 w := by
      rw [opposite 9678070504609959 8622270838355865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_436 w hm (extend h hn)

theorem solve_node_427 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_427 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865134938494753 w
  · exact solve_node_428 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435206404471071 w := by
      rw [opposite 10865134938494753 7435206404471071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_433 w hm (extend h hn)

theorem solve_node_439 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_439 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_435 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_436 w hm (extend h hn)

theorem solve_node_438 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_438 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722050968430434 w
  · exact solve_node_439 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578290374535390 w := by
      rw [opposite 9722050968430434 8578290374535390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_437 w hm (extend h hn)

theorem solve_node_442 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_442 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9677732275935399 w
  · exact solve_leaf_439 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622609067030425 w := by
      rw [opposite 9677732275935399 8622609067030425 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_440 w hm (extend h hn)

theorem solve_node_441 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_441 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9141374578718817 w
  · exact solve_leaf_438 w hm (extend h hp)
  · have hn : 0 ≤ eval 9158966764247007 w := by
      rw [opposite 9141374578718817 9158966764247007 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_442 w hm (extend h hn)

theorem solve_node_444 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_444 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314332404938914 w
  · exact solve_leaf_441 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986008938026910 w := by
      rw [opposite 8314332404938914 9986008938026910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_442 w hm (extend h hn)

theorem solve_node_443 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_443 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027558 w
  · exact solve_node_444 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667938266 w := by
      rw [opposite 9413779675027558 8886561667938266 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_443 w hm (extend h hn)

theorem solve_node_440 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_440 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414123272390753 w
  · exact solve_node_441 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886218070575071 w := by
      rw [opposite 9414123272390753 8886218070575071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_443 w hm (extend h hn)

theorem solve_node_437 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_437 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070504609959 w
  · exact solve_node_438 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270838355865 w := by
      rw [opposite 9678070504609959 8622270838355865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_440 w hm (extend h hn)

theorem solve_node_426 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_426 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702118 w
  · exact solve_node_427 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263706 w := by
      rw [opposite 9414117903702118 8886223439263706 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_437 w hm (extend h hn)

theorem solve_node_448 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_448 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_leaf_444 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_445 w hm (extend h hn)

theorem solve_node_447 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_447 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_448 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_446 w hm (extend h hn)

theorem solve_node_450 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_450 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314332404938914 w
  · exact solve_leaf_448 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986008938026910 w := by
      rw [opposite 8314332404938914 9986008938026910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_449 w hm (extend h hn)

theorem solve_node_449 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_449 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027558 w
  · exact solve_leaf_447 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667938266 w := by
      rw [opposite 9413779675027558 8886561667938266 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_450 w hm (extend h hn)

theorem solve_node_446 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_446 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414117903702118 w
  · exact solve_node_447 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886223439263706 w := by
      rw [opposite 9414117903702118 8886223439263706 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_449 w hm (extend h hn)

theorem solve_node_453 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_453 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8873092651030560 w
  · exact solve_leaf_450 w hm (extend h hp)
  · have hn : 0 ≤ eval 9427248691935264 w := by
      rw [opposite 8873092651030560 9427248691935264 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_451 w hm (extend h hn)

theorem solve_node_454 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_454 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 11085112610752359 w
  · exact solve_leaf_452 w hm (extend h hp)
  · have hn : 0 ≤ eval 7215228732213465 w := by
      rw [opposite 11085112610752359 7215228732213465 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_453 w hm (extend h hn)

theorem solve_node_452 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_452 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8314332404938914 w
  · exact solve_node_453 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986008938026910 w := by
      rw [opposite 8314332404938914 9986008938026910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_454 w hm (extend h hn)

theorem solve_node_456 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_456 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435769907582758 w
  · exact solve_leaf_454 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864571435383066 w := by
      rw [opposite 9435769907582758 8864571435383066 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_455 w hm (extend h hn)

theorem solve_node_457 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_457 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971872 w
  · exact solve_leaf_456 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717993952 w := by
      rw [opposite 9145772624971872 9154568717993952 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_457 w hm (extend h hn)

theorem solve_node_455 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_455 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8600275238401955 w
  · exact solve_node_456 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700066104563869 w := by
      rw [opposite 8600275238401955 9700066104563869 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_457 w hm (extend h hn)

theorem solve_node_451 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_451 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9985665340663715 w
  · exact solve_node_452 w hm (extend h hp)
  · have hn : 0 ≤ eval 8314676002302109 w := by
      rw [opposite 9985665340663715 8314676002302109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_455 w hm (extend h hn)

theorem solve_node_445 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_445 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249274344208361 w
  · exact solve_node_446 w hm (extend h hp)
  · have hn : 0 ≤ eval 8051066998757463 w := by
      rw [opposite 10249274344208361 8051066998757463 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_451 w hm (extend h hn)

theorem solve_node_425 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_425 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10776835948660848 w
  · exact solve_node_426 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523505394304976 w := by
      rw [opposite 10776835948660848 7523505394304976 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_445 w hm (extend h hn)

theorem solve_node_399 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_399 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8863884241946601 w
  · exact solve_node_400 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436457101019223 w := by
      rw [opposite 8863884241946601 9436457101019223 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_425 w hm (extend h hn)

theorem solve_node_464 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_464 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_leaf_458 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_459 w hm (extend h hn)

theorem solve_node_463 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_463 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150169598003296 w
  · exact solve_node_464 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150171744962528 w := by
      rw [opposite 9150169598003296 9150171744962528 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_460 w hm (extend h hn)

theorem solve_node_466 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_466 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_leaf_461 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_462 w hm (extend h hn)

theorem solve_node_465 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_465 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10293249272858596 w
  · exact solve_node_466 w hm (extend h hp)
  · have hn : 0 ≤ eval 8007092070107228 w := by
      rw [opposite 10293249272858596 8007092070107228 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_463 w hm (extend h hn)

theorem solve_node_462 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_462 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_node_463 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_465 w hm (extend h hn)

theorem solve_node_468 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_468 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777174177335408 w
  · exact solve_leaf_465 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523167165630416 w := by
      rw [opposite 10777174177335408 7523167165630416 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_466 w hm (extend h hn)

theorem solve_node_467 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_467 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027558 w
  · exact solve_leaf_464 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667938266 w := by
      rw [opposite 9413779675027558 8886561667938266 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_468 w hm (extend h hn)

theorem solve_node_461 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_461 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_462 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_467 w hm (extend h hn)

theorem solve_node_471 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_471 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6863320738834914 w
  · exact solve_leaf_467 w hm (extend h hp)
  · have hn : 0 ≤ eval 11437020604130910 w := by
      rw [opposite 6863320738834914 11437020604130910 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_468 w hm (extend h hn)

theorem solve_node_472 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_472 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10820478183806763 w
  · exact solve_leaf_469 w hm (extend h hp)
  · have hn : 0 ≤ eval 7479863159159061 w := by
      rw [opposite 10820478183806763 7479863159159061 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_470 w hm (extend h hn)

theorem solve_node_470 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_470 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374511081314 w
  · exact solve_node_471 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966831884510 w := by
      rw [opposite 9721374511081314 8578966831884510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_472 w hm (extend h hn)

theorem solve_node_474 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_474 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777174177335408 w
  · exact solve_leaf_472 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523167165630416 w := by
      rw [opposite 10777174177335408 7523167165630416 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_473 w hm (extend h hn)

theorem solve_node_473 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_473 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027558 w
  · exact solve_leaf_471 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667938266 w := by
      rw [opposite 9413779675027558 8886561667938266 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_474 w hm (extend h hn)

theorem solve_node_469 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_469 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070504609959 w
  · exact solve_node_470 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270838355865 w := by
      rw [opposite 9678070504609959 8622270838355865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_473 w hm (extend h hn)

theorem solve_node_460 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_460 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10865134938494753 w
  · exact solve_node_461 w hm (extend h hp)
  · have hn : 0 ≤ eval 7435206404471071 w := by
      rw [opposite 10865134938494753 7435206404471071 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_469 w hm (extend h hn)

theorem solve_node_478 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_478 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9722056253233314 w
  · exact solve_leaf_474 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578285089732510 w := by
      rw [opposite 9722056253233314 8578285089732510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_475 w hm (extend h hn)

theorem solve_node_479 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_479 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10777179628619883 w
  · exact solve_leaf_476 w hm (extend h hp)
  · have hn : 0 ≤ eval 7523161714345941 w := by
      rw [opposite 10777179628619883 7523161714345941 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_477 w hm (extend h hn)

theorem solve_node_477 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_477 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678075955894434 w
  · exact solve_node_478 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622265387071390 w := by
      rw [opposite 9678075955894434 8622265387071390 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_479 w hm (extend h hn)

theorem solve_node_481 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_481 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10821836383307873 w
  · exact solve_leaf_478 w hm (extend h hp)
  · have hn : 0 ≤ eval 7478504959657951 w := by
      rw [opposite 10821836383307873 7478504959657951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_479 w hm (extend h hn)

theorem solve_node_480 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_480 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578285091023075 w
  · exact solve_node_481 w hm (extend h hp)
  · have hn : 0 ≤ eval 9722056251942749 w := by
      rw [opposite 8578285091023075 9722056251942749 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_480 w hm (extend h hn)

theorem solve_node_476 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_476 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 6906619294021794 w
  · exact solve_node_477 w hm (extend h hp)
  · have hn : 0 ≤ eval 11393722048944030 w := by
      rw [opposite 6906619294021794 11393722048944030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_480 w hm (extend h hn)

theorem solve_node_483 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_483 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721712655869794 w
  · exact solve_leaf_481 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578628687096030 w := by
      rw [opposite 9721712655869794 8578628687096030 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_482 w hm (extend h hn)

theorem solve_node_485 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_485 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150033232795617 w
  · exact solve_leaf_483 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150308110170207 w := by
      rw [opposite 9150033232795617 9150308110170207 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_484 w hm (extend h hn)

theorem solve_node_488 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_488 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8599937009727395 w
  · exact solve_leaf_485 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700404333238429 w := by
      rw [opposite 8599937009727395 9700404333238429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_486 w hm (extend h hn)

theorem solve_node_489 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_489 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8863546013272041 w
  · exact solve_leaf_487 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436795329693783 w := by
      rw [opposite 8863546013272041 9436795329693783 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_488 w hm (extend h hn)

theorem solve_node_487 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_487 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9413779675027558 w
  · exact solve_node_488 w hm (extend h hp)
  · have hn : 0 ≤ eval 8886561667938266 w := by
      rw [opposite 9413779675027558 8886561667938266 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_489 w hm (extend h hn)

theorem solve_node_486 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_486 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8313994176264354 w
  · exact solve_node_487 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986347166701470 w := by
      rw [opposite 8313994176264354 9986347166701470 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_489 w hm (extend h hn)

theorem solve_node_484 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_484 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 7477817682335721 w
  · exact solve_node_485 w hm (extend h hp)
  · have hn : 0 ≤ eval 10822523660630103 w := by
      rw [opposite 7477817682335721 10822523660630103 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_486 w hm (extend h hn)

theorem solve_node_482 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_482 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10271602721552356 w
  · exact solve_node_483 w hm (extend h hp)
  · have hn : 0 ≤ eval 8028738621413468 w := by
      rw [opposite 10271602721552356 8028738621413468 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_484 w hm (extend h hn)

theorem solve_node_475 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_475 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_node_476 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_482 w hm (extend h hn)

theorem solve_node_459 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_459 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249956170246116 w
  · exact solve_node_460 w hm (extend h hp)
  · have hn : 0 ≤ eval 8050385172719708 w := by
      rw [opposite 10249956170246116 8050385172719708 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_475 w hm (extend h hn)

theorem solve_node_494 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_494 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 11085450839426919 w
  · exact solve_leaf_491 w hm (extend h hp)
  · have hn : 0 ≤ eval 7214890503538905 w := by
      rw [opposite 11085450839426919 7214890503538905 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_492 w hm (extend h hn)

theorem solve_node_493 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_493 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8313994176264354 w
  · exact solve_leaf_490 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986347166701470 w := by
      rw [opposite 8313994176264354 9986347166701470 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_494 w hm (extend h hn)

theorem solve_node_496 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_496 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971873 w
  · exact solve_leaf_494 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717993951 w := by
      rw [opposite 9145772624971873 9154568717993951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_495 w hm (extend h hn)

theorem solve_node_495 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_495 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748001 w
  · exact solve_leaf_493 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217823 w := by
      rw [opposite 9150103025748001 9150238317217823 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_496 w hm (extend h hn)

theorem solve_node_492 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_492 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9985665340663715 w
  · exact solve_node_493 w hm (extend h hp)
  · have hn : 0 ≤ eval 8314676002302109 w := by
      rw [opposite 9985665340663715 8314676002302109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_495 w hm (extend h hn)

theorem solve_node_499 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_499 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9678070504609959 w
  · exact solve_leaf_496 w hm (extend h hp)
  · have hn : 0 ≤ eval 8622270838355865 w := by
      rw [opposite 9678070504609959 8622270838355865 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_497 w hm (extend h hn)

theorem solve_node_498 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_498 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249956170246116 w
  · exact solve_node_499 w hm (extend h hp)
  · have hn : 0 ≤ eval 8050385172719708 w := by
      rw [opposite 10249956170246116 8050385172719708 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_498 w hm (extend h hn)

theorem solve_node_501 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_501 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8578628603209955 w
  · exact solve_leaf_499 w hm (extend h hp)
  · have hn : 0 ≤ eval 9721712739755869 w := by
      rw [opposite 8578628603209955 9721712739755869 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_500 w hm (extend h hn)

theorem solve_node_500 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_500 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145772624971873 w
  · exact solve_node_501 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154568717993951 w := by
      rw [opposite 9145772624971873 9154568717993951 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_501 w hm (extend h hn)

theorem solve_node_497 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_497 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9414461501065313 w
  · exact solve_node_498 w hm (extend h hp)
  · have hn : 0 ≤ eval 8885879841900511 w := by
      rw [opposite 9414461501065313 8885879841900511 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_500 w hm (extend h hn)

theorem solve_node_491 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_491 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721374511081314 w
  · exact solve_node_492 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578966831884510 w := by
      rw [opposite 9721374511081314 8578966831884510 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_497 w hm (extend h hn)

theorem solve_node_505 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_505 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8863546013272041 w
  · exact solve_leaf_503 w hm (extend h hp)
  · have hn : 0 ≤ eval 9436795329693783 w := by
      rw [opposite 8863546013272041 9436795329693783 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_504 w hm (extend h hn)

theorem solve_node_504 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_504 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9721369059796839 w
  · exact solve_leaf_502 w hm (extend h hp)
  · have hn : 0 ≤ eval 8578972283168985 w := by
      rw [opposite 9721369059796839 8578972283168985 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_505 w hm (extend h hn)

theorem solve_node_507 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_507 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8599937009727395 w
  · exact solve_leaf_505 w hm (extend h hp)
  · have hn : 0 ≤ eval 9700404333238429 w := by
      rw [opposite 8599937009727395 9700404333238429 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_506 w hm (extend h hn)

theorem solve_node_506 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_506 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748001 w
  · exact solve_node_507 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217823 w := by
      rw [opposite 9150103025748001 9150238317217823 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_507 w hm (extend h hn)

theorem solve_node_503 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_503 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9435431678908198 w
  · exact solve_node_504 w hm (extend h hp)
  · have hn : 0 ≤ eval 8864909664057626 w := by
      rw [opposite 9435431678908198 8864909664057626 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_506 w hm (extend h hn)

theorem solve_node_510 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_510 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 11085450839426919 w
  · exact solve_leaf_509 w hm (extend h hp)
  · have hn : 0 ≤ eval 7214890503538905 w := by
      rw [opposite 11085450839426919 7214890503538905 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_510 w hm (extend h hn)

theorem solve_node_509 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_509 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8313994176264354 w
  · exact solve_leaf_508 w hm (extend h hp)
  · have hn : 0 ≤ eval 9986347166701470 w := by
      rw [opposite 8313994176264354 9986347166701470 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_510 w hm (extend h hn)

theorem solve_node_511 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_511 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748001 w
  · exact solve_leaf_511 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217823 w := by
      rw [opposite 9150103025748001 9150238317217823 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_leaf_512 w hm (extend h hn)

theorem solve_node_508 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_508 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9985665340663715 w
  · exact solve_node_509 w hm (extend h hp)
  · have hn : 0 ≤ eval 8314676002302109 w := by
      rw [opposite 9985665340663715 8314676002302109 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_511 w hm (extend h hn)

theorem solve_node_502 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_502 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 8873025005295648 w
  · exact solve_node_503 w hm (extend h hp)
  · have hn : 0 ≤ eval 9427316337670176 w := by
      rw [opposite 8873025005295648 9427316337670176 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_508 w hm (extend h hn)

theorem solve_node_490 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_490 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9145840270706784 w
  · exact solve_node_491 w hm (extend h hp)
  · have hn : 0 ≤ eval 9154501072259040 w := by
      rw [opposite 9145840270706784 9154501072259040 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_502 w hm (extend h hn)

theorem solve_node_458 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_458 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 10249274344208361 w
  · exact solve_node_459 w hm (extend h hp)
  · have hn : 0 ≤ eval 8051066998757463 w := by
      rw [opposite 10249274344208361 8051066998757463 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_490 w hm (extend h hn)

theorem solve_node_398 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_398 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150103025748000 w
  · exact solve_node_399 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150238317217824 w := by
      rw [opposite 9150103025748000 9150238317217824 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_458 w hm (extend h hn)

theorem solve_node_254 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_254 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9699722508490599 w
  · exact solve_node_255 w hm (extend h hp)
  · have hn : 0 ≤ eval 8600618834475225 w := by
      rw [opposite 9699722508490599 8600618834475225 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_398 w hm (extend h hn)

theorem solve_node_0 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : Pos ctx_node_0 w) : Sparse w := by
  by_cases hp : 0 ≤ eval 9150170671740897 w
  · exact solve_node_1 w hm (extend h hp)
  · have hn : 0 ≤ eval 9150170671224927 w := by
      rw [opposite 9150170671740897 9150170671224927 w (by decide +kernel)]
      exact neg_nonneg.mpr (le_of_not_ge hp)
    exact solve_node_254 w hm (extend h hn)

theorem sparse_of_base (w : V → ℝ) (hm : (∑ x, w x) = 1) (h : Pos baseRows w) :
    Sparse w := solve_node_0 w hm h

end W160NineRouting
