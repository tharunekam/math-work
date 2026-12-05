import Mathlib

namespace MidpointQuartic.Diagonal

/-- An exact-support quartic block on 1 coordinates with 1 nonzero diagonal weights. -/
theorem block_1_1 (x0 : ℝ)
    (h0 : (3 : ℝ) * x0 = 0) :
    x0 = 0 := by
  linear_combination (1/3) * h0

/-- An exact-support quartic block on 2 coordinates with 1 nonzero diagonal weights. -/
theorem block_2_1 (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : (10 : ℝ) * x0 + (-2 : ℝ) * x3 = 0)
    (h1 : (7 : ℝ) * x1 = 0)
    (h2 : (5 : ℝ) * x2 + (-4 : ℝ) * x5 = 0)
    (h3 : x0 = 0)
    (h4 : (6 : ℝ) * x1 + (-4 : ℝ) * x4 = 0)
    (h5 : (2 : ℝ) * x5 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h3
  · linear_combination (1/7) * h1
  · linear_combination (1/5) * h2 + (2/5) * h5
  · linear_combination (-1/2) * h0 + (5) * h3
  · linear_combination (3/14) * h1 + (-1/4) * h4
  · linear_combination (1/2) * h5

/-- An exact-support quartic block on 2 coordinates with 2 nonzero diagonal weights. -/
theorem block_2_2 (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : (10 : ℝ) * x0 + (-2 : ℝ) * x3 = 0)
    (h1 : (-4 : ℝ) * x0 + (7 : ℝ) * x1 + (5 : ℝ) * x3 = 0)
    (h2 : (5 : ℝ) * x2 + (7 : ℝ) * x4 + (-4 : ℝ) * x5 = 0)
    (h3 : (2 : ℝ) * x0 + (6 : ℝ) * x1 + (-4 : ℝ) * x4 = 0)
    (h4 : x0 = 0)
    (h5 : (-4 : ℝ) * x1 + (6 : ℝ) * x4 + (2 : ℝ) * x5 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h4
  · linear_combination (5/14) * h0 + (1/7) * h1 + (-3) * h4
  · linear_combination (-41/28) * h0 + (-41/70) * h1 + (1/5) * h2 + (19/20) * h3 + (52/5) * h4 + (2/5) * h5
  · linear_combination (-1/2) * h0 + (5) * h4
  · linear_combination (15/28) * h0 + (3/14) * h1 + (-1/4) * h3 + (-4) * h4
  · linear_combination (-25/28) * h0 + (-5/14) * h1 + (3/4) * h3 + (6) * h4 + (1/2) * h5

/-- An exact-support quartic block on 3 coordinates with 1 nonzero diagonal weights. -/
theorem block_3_1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ)
    (h0 : (14 : ℝ) * x0 = 0)
    (h1 : (10 : ℝ) * x1 + (-4 : ℝ) * x4 + (-4 : ℝ) * x7 = 0)
    (h2 : (5 : ℝ) * x2 + (-4 : ℝ) * x8 = 0)
    (h3 : (6 : ℝ) * x0 + (-4 : ℝ) * x3 = 0)
    (h4 : (4 : ℝ) * x4 + (2 : ℝ) * x7 = 0)
    (h5 : (10 : ℝ) * x2 + (-4 : ℝ) * x5 + (-4 : ℝ) * x8 = 0)
    (h6 : (6 : ℝ) * x0 + (-4 : ℝ) * x6 = 0)
    (h7 : (5 : ℝ) * x1 + (-4 : ℝ) * x4 = 0)
    (h8 : (2 : ℝ) * x5 + (4 : ℝ) * x8 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/14) * h0
  · linear_combination (1/15) * h1 + (2/15) * h4 + (1/15) * h7
  · linear_combination (1/15) * h2 + (1/15) * h5 + (2/15) * h8
  · linear_combination (3/28) * h0 + (-1/4) * h3
  · linear_combination (1/12) * h1 + (1/6) * h4 + (-1/6) * h7
  · linear_combination (1/3) * h2 + (-1/6) * h5 + (1/6) * h8
  · linear_combination (3/28) * h0 + (-1/4) * h6
  · linear_combination (-1/6) * h1 + (1/6) * h4 + (1/3) * h7
  · linear_combination (-1/6) * h2 + (1/12) * h5 + (1/6) * h8

/-- An exact-support quartic block on 3 coordinates with 2 nonzero diagonal weights. -/
theorem block_3_2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ)
    (h0 : (14 : ℝ) * x0 = 0)
    (h1 : (4 : ℝ) * x0 + (10 : ℝ) * x1 + (-4 : ℝ) * x4 + (2 : ℝ) * x6 + (-4 : ℝ) * x7 = 0)
    (h2 : (5 : ℝ) * x2 + (-4 : ℝ) * x8 = 0)
    (h3 : (-4 : ℝ) * x0 + (10 : ℝ) * x3 + (4 : ℝ) * x4 + (-4 : ℝ) * x6 + (2 : ℝ) * x7 = 0)
    (h4 : (14 : ℝ) * x4 = 0)
    (h5 : (2 : ℝ) * x5 + (4 : ℝ) * x8 = 0)
    (h6 : (6 : ℝ) * x0 + (-4 : ℝ) * x6 = 0)
    (h7 : (6 : ℝ) * x0 + (-4 : ℝ) * x3 = 0)
    (h8 : (10 : ℝ) * x2 + (-4 : ℝ) * x5 + (-4 : ℝ) * x8 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/14) * h0
  · linear_combination (-17/140) * h0 + (1/10) * h1 + (1/5) * h3 + (-1/35) * h4 + (-3/20) * h6 + (1/2) * h7
  · linear_combination (1/15) * h2 + (2/15) * h5 + (1/15) * h8
  · linear_combination (3/28) * h0 + (-1/4) * h7
  · linear_combination (1/14) * h4
  · linear_combination (1/3) * h2 + (1/6) * h5 + (-1/6) * h8
  · linear_combination (3/28) * h0 + (-1/4) * h6
  · linear_combination (-5/28) * h0 + (1/2) * h3 + (-1/7) * h4 + (-1/2) * h6 + (5/4) * h7
  · linear_combination (-1/6) * h2 + (1/6) * h5 + (1/12) * h8

/-- An exact-support quartic block on 3 coordinates with 3 nonzero diagonal weights. -/
theorem block_3_3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ)
    (h0 : (14 : ℝ) * x0 = 0)
    (h1 : (4 : ℝ) * x0 + (10 : ℝ) * x1 + (-4 : ℝ) * x4 + (2 : ℝ) * x6 + (-4 : ℝ) * x7 = 0)
    (h2 : (-4 : ℝ) * x0 + (5 : ℝ) * x2 + (5 : ℝ) * x6 + (-4 : ℝ) * x8 = 0)
    (h3 : (-4 : ℝ) * x0 + (-4 : ℝ) * x3 + (2 : ℝ) * x5 + (10 : ℝ) * x6 + (4 : ℝ) * x8 = 0)
    (h4 : (-4 : ℝ) * x0 + (10 : ℝ) * x3 + (4 : ℝ) * x4 + (-4 : ℝ) * x6 + (2 : ℝ) * x7 = 0)
    (h5 : (14 : ℝ) * x4 = 0)
    (h6 : (6 : ℝ) * x0 + (-4 : ℝ) * x6 = 0)
    (h7 : (-4 : ℝ) * x1 + (2 : ℝ) * x2 + (-4 : ℝ) * x4 + (10 : ℝ) * x7 + (4 : ℝ) * x8 = 0)
    (h8 : (-4 : ℝ) * x2 + (6 : ℝ) * x8 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/14) * h0
  · linear_combination (-1/28) * h0 + (5/42) * h1 + (-2/21) * h2 + (1/21) * h5 + (-5/84) * h6 + (1/21) * h7 + (-2/21) * h8
  · linear_combination (-3/28) * h0 + (3/7) * h2 + (15/28) * h6 + (2/7) * h8
  · linear_combination (9/140) * h0 + (-1/105) * h1 + (1/21) * h2 + (1/10) * h4 + (-4/105) * h5 + (-19/420) * h6 + (-1/42) * h7 + (1/21) * h8
  · linear_combination (1/14) * h5
  · linear_combination (-17/140) * h0 + (-2/105) * h1 + (-10/21) * h2 + (1/2) * h3 + (1/5) * h4 + (-8/105) * h5 + (187/420) * h6 + (-1/21) * h7 + (-13/21) * h8
  · linear_combination (3/28) * h0 + (-1/4) * h6
  · linear_combination (1/28) * h0 + (1/21) * h1 + (-5/21) * h2 + (1/21) * h5 + (-23/84) * h6 + (5/42) * h7 + (-5/21) * h8
  · linear_combination (-1/14) * h0 + (2/7) * h2 + (5/14) * h6 + (5/14) * h8

/-- An exact-support quartic block on 4 coordinates with 1 nonzero diagonal weights. -/
theorem block_4_1 (x0 x1 x2 x3 : ℝ)
    (h0 : (10 : ℝ) * x0 + (-4 : ℝ) * x2 + (-4 : ℝ) * x3 = 0)
    (h1 : (10 : ℝ) * x0 + (-4 : ℝ) * x1 + (-4 : ℝ) * x3 = 0)
    (h2 : (10 : ℝ) * x0 + (-4 : ℝ) * x1 + (-4 : ℝ) * x2 = 0)
    (h3 : (4 : ℝ) * x1 + (4 : ℝ) * x2 + (4 : ℝ) * x3 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1/30) * h0 + (1/30) * h1 + (1/30) * h2 + (1/15) * h3
  · linear_combination (1/6) * h0 + (-1/12) * h1 + (-1/12) * h2 + (1/12) * h3
  · linear_combination (-1/12) * h0 + (1/6) * h1 + (-1/12) * h2 + (1/12) * h3
  · linear_combination (-1/12) * h0 + (-1/12) * h1 + (1/6) * h2 + (1/12) * h3

/-- An exact-support quartic block on 4 coordinates with 2 nonzero diagonal weights. -/
theorem block_4_2 (x0 x1 x2 x3 : ℝ)
    (h0 : (4 : ℝ) * x0 + (4 : ℝ) * x2 + (4 : ℝ) * x3 = 0)
    (h1 : (10 : ℝ) * x0 + (-4 : ℝ) * x1 + (-4 : ℝ) * x3 = 0)
    (h2 : (10 : ℝ) * x0 + (-4 : ℝ) * x2 + (-4 : ℝ) * x3 = 0)
    (h3 : (-4 : ℝ) * x0 + (10 : ℝ) * x1 + (-4 : ℝ) * x3 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1/14) * h0 + (1/14) * h2
  · linear_combination (1/14) * h0 + (-1/14) * h1 + (1/14) * h2 + (1/14) * h3
  · linear_combination (1/14) * h0 + (5/28) * h1 + (-5/28) * h2 + (1/14) * h3
  · linear_combination (3/28) * h0 + (-5/28) * h1 + (3/28) * h2 + (-1/14) * h3

/-- An exact-support quartic block on 4 coordinates with 3 nonzero diagonal weights. -/
theorem block_4_3 (x0 x1 x2 x3 : ℝ)
    (h0 : (4 : ℝ) * x0 + (4 : ℝ) * x2 + (4 : ℝ) * x3 = 0)
    (h1 : (4 : ℝ) * x0 + (4 : ℝ) * x1 + (4 : ℝ) * x3 = 0)
    (h2 : (-4 : ℝ) * x0 + (10 : ℝ) * x2 + (-4 : ℝ) * x3 = 0)
    (h3 : (10 : ℝ) * x0 + (-4 : ℝ) * x2 + (-4 : ℝ) * x3 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1/14) * h0 + (1/14) * h3
  · linear_combination (-5/28) * h0 + (1/4) * h1 + (1/14) * h2
  · linear_combination (1/14) * h0 + (1/14) * h2
  · linear_combination (3/28) * h0 + (-1/14) * h2 + (-1/14) * h3

/-- An exact-support quartic block on 4 coordinates with 4 nonzero diagonal weights. -/
theorem block_4_4 (x0 x1 x2 x3 : ℝ)
    (h0 : (4 : ℝ) * x0 + (4 : ℝ) * x2 + (4 : ℝ) * x3 = 0)
    (h1 : (4 : ℝ) * x0 + (4 : ℝ) * x1 + (4 : ℝ) * x3 = 0)
    (h2 : (-4 : ℝ) * x0 + (10 : ℝ) * x2 + (-4 : ℝ) * x3 = 0)
    (h3 : (-4 : ℝ) * x0 + (-4 : ℝ) * x2 + (10 : ℝ) * x3 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (3/28) * h0 + (-1/14) * h2 + (-1/14) * h3
  · linear_combination (-5/28) * h0 + (1/4) * h1 + (1/14) * h2
  · linear_combination (1/14) * h0 + (1/14) * h2
  · linear_combination (1/14) * h0 + (1/14) * h3

end MidpointQuartic.Diagonal
