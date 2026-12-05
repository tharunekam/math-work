import Mathlib

namespace W160NineRouting
open scoped BigOperators
open W160NineMeaning W160LinearMeaning W160AllCells

def Sparse (w : V → ℝ) : Prop := ∃ t : V → ℝ,
  (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x, t x) = 1/2 ∧ W160Interpolation.edge rel t t ≤ 1/25

def Pos (rows : List ℕ) (w : V → ℝ) : Prop := ∀ r ∈ rows, 0 ≤ eval r w

theorem extend {rows : List ℕ} {k : ℕ} {w : V → ℝ} (h : Pos rows w) (hk : 0 ≤ eval k w) :
    Pos (k::rows) w := by
  intro r hr
  rcases List.mem_cons.mp hr with hr | hr
  · simpa only [hr] using hk
  · exact h r hr

def rows_0 : Array ℕ := #[9721712657180514, 8292347624958114, 9700066104563874, 9154568717993951, 9150238317217823, 9700060737165474, 8314337773627554, 9699722507200674, 9150170671482913]
def mult_0 : Array ℕ := #[1, 1, 2, 10, 10, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_0 : matrixOK simplex_0 rows_0 mult_0 1 = true := by decide +kernel
theorem region_0 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700066104563874 w)
    (a3 : 0 ≤ eval 9154568717993951 w)
    (a4 : 0 ≤ eval 9150238317217823 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 8314337773627554 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9150170671482913 w)
    : Sparse w := by
  apply good_root_0 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_0 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_1 : Array ℕ := #[9721712657180514, 8292685853632674, 9700066104563869, 9154568717993952, 9700060737165474, 9150103025748000, 8314676002302109, 9699722507200674, 9150170671482913]
def mult_1 : Array ℕ := #[1, 1, 2, 10, 1, 5, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_1 : matrixOK simplex_1 rows_1 mult_1 1 = true := by decide +kernel
theorem region_1 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700066104563869 w)
    (a3 : 0 ≤ eval 9154568717993952 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9150103025748000 w)
    (a6 : 0 ≤ eval 8314676002302109 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9150170671482913 w)
    : Sparse w := by
  apply good_root_1 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_1 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_2 : Array ℕ := #[9721712657180514, 8292685853632674, 9986008938026910, 7215228732213465, 9700060737165474, 9150103025748000, 9699722507200674, 9985665340663715, 8314676002302114]
def mult_2 : Array ℕ := #[1, 1, 2, 2, 1, 5, 1, 3, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_2 : matrixOK simplex_2 rows_2 mult_2 1 = true := by decide +kernel
theorem region_2 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9986008938026910 w)
    (a3 : 0 ≤ eval 7215228732213465 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9150103025748000 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9985665340663715 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_2 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_2 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_3 : Array ℕ := #[9721712657180514, 8292347624958114, 9700404333238429, 9154501072259040, 9700060737165474, 8314676002302109, 9699722507200674, 9150238317217824, 9150103025748001]
def mult_3 : Array ℕ := #[1, 1, 2, 10, 1, 2, 1, 5, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_3 : matrixOK simplex_3 rows_3 mult_3 1 = true := by decide +kernel
theorem region_3 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700404333238429 w)
    (a3 : 0 ≤ eval 9154501072259040 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 8314676002302109 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9150103025748001 w)
    : Sparse w := by
  apply good_root_3 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_3 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_4 : Array ℕ := #[9721712657180514, 8292347624958114, 9986347166701470, 7214890503538905, 9700060737165474, 9699722507200674, 9985665340663715, 9150238317217824, 8314337773627554]
def mult_4 : Array ℕ := #[1, 1, 2, 2, 1, 1, 3, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_4 : matrixOK simplex_4 rows_4 mult_4 1 = true := by decide +kernel
theorem region_4 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9986347166701470 w)
    (a3 : 0 ≤ eval 7214890503538905 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 9985665340663715 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_4 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_4 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_5 : Array ℕ := #[9721712657180514, 8292347624958114, 9722056337119069, 9150238317217823, 9700060737165474, 8314337773627554, 9145772624971873, 9721712739755869, 9150170671482913]
def mult_5 : Array ℕ := #[1, 1, 2, 10, 1, 2, 5, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_5 : matrixOK simplex_5 rows_5 mult_5 1 = true := by decide +kernel
theorem region_5 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9150238317217823 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 8314337773627554 w)
    (a6 : 0 ≤ eval 9145772624971873 w)
    (a7 : 0 ≤ eval 9721712739755869 w)
    (a8 : 0 ≤ eval 9150170671482913 w)
    : Sparse w := by
  apply good_root_5 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_5 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_6 : Array ℕ := #[9721712657180514, 8292347624958114, 9722056337119069, 8578966831884510, 9700060737165474, 8885879841900511, 9699722507200674, 9721712739755874, 8578628603209955]
def mult_6 : Array ℕ := #[1, 1, 2, 2, 1, 2, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_6 : matrixOK simplex_6 rows_6 mult_6 1 = true := by decide +kernel
theorem region_6 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8578966831884510 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 8885879841900511 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8578628603209955 w)
    : Sparse w := by
  apply good_root_6 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_6 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_7 : Array ℕ := #[9721712657180514, 8292347624958114, 9722056337119069, 8050385172719708, 9700060737165474, 9699722507200674, 9414461501065313, 9721712739755874, 8314337773627554]
def mult_7 : Array ℕ := #[1, 1, 2, 2, 1, 1, 3, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_7 : matrixOK simplex_7 rows_7 mult_7 1 = true := by decide +kernel
theorem region_7 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8050385172719708 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 9414461501065313 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_7 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_7 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_8 : Array ℕ := #[9721712657180514, 8292685853632674, 9722056337119069, 9700060737165474, 9150103025748000, 8314676002302109, 9145772624971872, 9721712739755874, 9150170671482913]
def mult_8 : Array ℕ := #[1, 1, 2, 1, 5, 2, 5, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_8 : matrixOK simplex_8 rows_8 mult_8 1 = true := by decide +kernel
theorem region_8 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9150103025748000 w)
    (a5 : 0 ≤ eval 8314676002302109 w)
    (a6 : 0 ≤ eval 9145772624971872 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 9150170671482913 w)
    : Sparse w := by
  apply good_root_8 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_8 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_9 : Array ℕ := #[9721712657180514, 8292685853632674, 8051066998757463, 9700060737165474, 9150103025748000, 9699722507200674, 11085112610752359, 9721712739755874, 8314676002302114]
def mult_9 : Array ℕ := #[1, 1, 2, 1, 5, 1, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_9 : matrixOK simplex_9 rows_9 mult_9 1 = true := by decide +kernel
theorem region_9 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 8051066998757463 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9150103025748000 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 11085112610752359 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_9 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_9 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_10 : Array ℕ := #[9721712657180514, 8292347624958114, 9722056337119069, 9700060737165474, 8314676002302109, 9145840270706784, 9721374511081314, 9150238317217824, 9150103025748001]
def mult_10 : Array ℕ := #[1, 1, 2, 1, 2, 5, 1, 5, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_10 : matrixOK simplex_10 rows_10 mult_10 1 = true := by decide +kernel
theorem region_10 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 8314676002302109 w)
    (a5 : 0 ≤ eval 9145840270706784 w)
    (a6 : 0 ≤ eval 9721374511081314 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9150103025748001 w)
    : Sparse w := by
  apply good_root_10 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_10 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_11 : Array ℕ := #[9721712657180514, 8292347624958114, 8051066998757463, 9700060737165474, 9699722507200674, 11085450839426919, 9721374511081314, 9150238317217824, 8314337773627554]
def mult_11 : Array ℕ := #[1, 1, 2, 1, 1, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_11 : matrixOK simplex_11 rows_11 mult_11 1 = true := by decide +kernel
theorem region_11 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8051066998757463 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9699722507200674 w)
    (a5 : 0 ≤ eval 11085450839426919 w)
    (a6 : 0 ≤ eval 9721374511081314 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_11 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_11 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_12 : Array ℕ := #[9721712657180514, 8292347624958114, 8622270838355865, 9700060737165474, 9699722507200674, 10249956170246116, 8578966831884510, 9721712739755874, 8314337773627554]
def mult_12 : Array ℕ := #[2, 2, 4, 2, 2, 3, 3, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_12 : matrixOK simplex_12 rows_12 mult_12 2 = true := by decide +kernel
theorem region_12 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8622270838355865 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9699722507200674 w)
    (a5 : 0 ≤ eval 10249956170246116 w)
    (a6 : 0 ≤ eval 8578966831884510 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_12 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_12 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_13 : Array ℕ := #[9721712657180514, 8292685853632674, 9722056337119069, 9700060737165474, 9150103025748000, 8864571435383066, 9699722507200674, 8600275238401955, 9700066104563874]
def mult_13 : Array ℕ := #[1, 1, 2, 1, 5, 2, 1, 3, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_13 : matrixOK simplex_13 rows_13 mult_13 1 = true := by decide +kernel
theorem region_13 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9150103025748000 w)
    (a5 : 0 ≤ eval 8864571435383066 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 8600275238401955 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_13 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_13 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_14 : Array ℕ := #[9721712657180514, 8292685853632674, 8051066998757463, 9700060737165474, 9150103025748000, 9427248691935264, 8314332404938914, 9985665340663715, 8314676002302114]
def mult_14 : Array ℕ := #[1, 1, 2, 1, 5, 5, 1, 3, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_14 : matrixOK simplex_14 rows_14 mult_14 1 = true := by decide +kernel
theorem region_14 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 8051066998757463 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9150103025748000 w)
    (a5 : 0 ≤ eval 9427248691935264 w)
    (a6 : 0 ≤ eval 8314332404938914 w)
    (a7 : 0 ≤ eval 9985665340663715 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_14 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_14 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_15 : Array ℕ := #[9721712657180514, 8292685853632674, 9436457101019223, 9700060737165474, 9150103025748000, 9699722507200674, 9435769907582758, 8873092651030560, 9700066104563874]
def mult_15 : Array ℕ := #[2, 2, 4, 2, 10, 2, 3, 15, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_15 : matrixOK simplex_15 rows_15 mult_15 2 = true := by decide +kernel
theorem region_15 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9436457101019223 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9150103025748000 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 9435769907582758 w)
    (a7 : 0 ≤ eval 8873092651030560 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_15 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_15 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_16 : Array ℕ := #[9721712657180514, 8292347624958114, 9722056337119069, 9700060737165474, 8864909664057626, 9699722507200674, 8599937009727395, 9150238317217824, 9700066104563874]
def mult_16 : Array ℕ := #[1, 1, 2, 1, 2, 1, 3, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_16 : matrixOK simplex_16 rows_16 mult_16 1 = true := by decide +kernel
theorem region_16 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 8864909664057626 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8599937009727395 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_16 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_16 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_17 : Array ℕ := #[9721712657180514, 8292347624958114, 8051066998757463, 9700060737165474, 9427316337670176, 8313994176264354, 9985665340663715, 9150238317217824, 8314337773627554]
def mult_17 : Array ℕ := #[1, 1, 2, 1, 5, 1, 3, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_17 : matrixOK simplex_17 rows_17 mult_17 1 = true := by decide +kernel
theorem region_17 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8051066998757463 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9427316337670176 w)
    (a5 : 0 ≤ eval 8313994176264354 w)
    (a6 : 0 ≤ eval 9985665340663715 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_17 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_17 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_18 : Array ℕ := #[9721712657180514, 8292347624958114, 9436795329693783, 9700060737165474, 9699722507200674, 9435431678908198, 8873025005295648, 9150238317217824, 9700066104563874]
def mult_18 : Array ℕ := #[2, 2, 4, 2, 2, 3, 15, 10, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_18 : matrixOK simplex_18 rows_18 mult_18 2 = true := by decide +kernel
theorem region_18 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9436795329693783 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9699722507200674 w)
    (a5 : 0 ≤ eval 9435431678908198 w)
    (a6 : 0 ≤ eval 8873025005295648 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_18 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_18 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_19 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 9150103025748000, 9436457101019223, 8314332404938914, 8886561667938266, 10249274344208361, 8314676002302114]
def mult_19 : Array ℕ := #[1, 1, 1, 5, 1, 1, 3, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_19 : matrixOK simplex_19 rows_19 mult_19 1 = true := by decide +kernel
theorem region_19 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9150103025748000 w)
    (a4 : 0 ≤ eval 9436457101019223 w)
    (a5 : 0 ≤ eval 8314332404938914 w)
    (a6 : 0 ≤ eval 8886561667938266 w)
    (a7 : 0 ≤ eval 10249274344208361 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_19 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_19 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_20 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 8886223439263706, 9436457101019223, 8314332404938914, 9722056337119069, 9413779675027558, 8314676002302114]
def mult_20 : Array ℕ := #[1, 1, 1, 1, 1, 1, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_20 : matrixOK simplex_20 rows_20 mult_20 1 = true := by decide +kernel
theorem region_20 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8886223439263706 w)
    (a4 : 0 ≤ eval 9436457101019223 w)
    (a5 : 0 ≤ eval 8314332404938914 w)
    (a6 : 0 ≤ eval 9722056337119069 w)
    (a7 : 0 ≤ eval 9413779675027558 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_20 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_20 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_21 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 9150103025748000, 8600618834475225, 9986008938026910, 7523505394304976, 10249274344208361, 8314676002302114]
def mult_21 : Array ℕ := #[1, 1, 1, 5, 1, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_21 : matrixOK simplex_21 rows_21 mult_21 1 = true := by decide +kernel
theorem region_21 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9150103025748000 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9986008938026910 w)
    (a6 : 0 ≤ eval 7523505394304976 w)
    (a7 : 0 ≤ eval 10249274344208361 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_21 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_21 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_22 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 8622270838355865, 8600618834475225, 9722056337119069, 9141374578718817, 9721712739755874, 8314676002302114]
def mult_22 : Array ℕ := #[2, 2, 2, 2, 2, 3, 15, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_22 : matrixOK simplex_22 rows_22 mult_22 2 = true := by decide +kernel
theorem region_22 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8622270838355865 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 9141374578718817 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_22 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_22 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_23 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 9150103025748000, 8600618834475225, 8886561667938266, 10776835948660848, 8622609067030425, 8314676002302114]
def mult_23 : Array ℕ := #[1, 1, 1, 5, 1, 3, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_23 : matrixOK simplex_23 rows_23 mult_23 1 = true := by decide +kernel
theorem region_23 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9150103025748000 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 8886561667938266 w)
    (a6 : 0 ≤ eval 10776835948660848 w)
    (a7 : 0 ≤ eval 8622609067030425 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_23 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_23 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_24 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 8622270838355865, 8600618834475225, 9414123272390753, 9158966764247007, 9677732275935399, 8314676002302114]
def mult_24 : Array ℕ := #[1, 1, 1, 1, 1, 3, 10, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_24 : matrixOK simplex_24 rows_24 mult_24 1 = true := by decide +kernel
theorem region_24 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8622270838355865 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9414123272390753 w)
    (a6 : 0 ≤ eval 9158966764247007 w)
    (a7 : 0 ≤ eval 9677732275935399 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_24 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_24 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_25 : Array ℕ := #[9721712657180514, 8292685853632674, 9700060737165474, 8886223439263706, 8600618834475225, 9986008938026910, 8886218070575071, 9413779675027558, 8314676002302114]
def mult_25 : Array ℕ := #[1, 1, 1, 1, 1, 2, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_25 : matrixOK simplex_25 rows_25 mult_25 1 = true := by decide +kernel
theorem region_25 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8886223439263706 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9986008938026910 w)
    (a6 : 0 ≤ eval 8886218070575071 w)
    (a7 : 0 ≤ eval 9413779675027558 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_25 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_25 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_26 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 8314337773627554, 8600618834475225, 9722056337119069, 9150033232795617, 9700066104563874, 8314676002302114]
def mult_26 : Array ℕ := #[2, 2, 2, 2, 2, 3, 15, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_26 : matrixOK simplex_26 rows_26 mult_26 2 = true := by decide +kernel
theorem region_26 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 9150033232795617 w)
    (a7 : 0 ≤ eval 9700066104563874 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_26 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_26 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_27 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 8863546013272041, 9699722507200674, 9722056337119069, 8051066998757463, 8863884241946601, 9700066104563874]
def mult_27 : Array ℕ := #[2, 2, 2, 2, 2, 3, 3, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_27 : matrixOK simplex_27 rows_27 mult_27 2 = true := by decide +kernel
theorem region_27 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8863546013272041 w)
    (a4 : 0 ≤ eval 9699722507200674 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 8051066998757463 w)
    (a7 : 0 ≤ eval 8863884241946601 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_27 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_27 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_28 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 7477817682335721, 8600618834475225, 9722056337119069, 8863884241946601, 10821847203280983, 8314676002302114]
def mult_28 : Array ℕ := #[2, 2, 2, 1, 2, 3, 4, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_28 : matrixOK simplex_28 rows_28 mult_28 2 = true := by decide +kernel
theorem region_28 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 7477817682335721 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 8863884241946601 w)
    (a7 : 0 ≤ eval 10821847203280983 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_28 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_28 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_29 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 7477817682335721, 8600618834475225, 9722056337119069, 10249274344208361, 7478494139684841, 9150308110170207]
def mult_29 : Array ℕ := #[2, 2, 2, 1, 2, 3, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_29 : matrixOK simplex_29 rows_29 mult_29 2 = true := by decide +kernel
theorem region_29 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 7477817682335721 w)
    (a4 : 0 ≤ eval 8600618834475225 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 10249274344208361 w)
    (a7 : 0 ≤ eval 7478494139684841 w)
    (a8 : 0 ≤ eval 9150308110170207 w)
    : Sparse w := by
  apply good_root_29 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_29 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_30 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 8600962431838425, 8050723400104353, 10821160011134433, 8314676002302114, 9699722507200674]
def mult_30 : Array ℕ := #[1, 5, 5, 1, 1, 1, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_30 : matrixOK simplex_30 rows_30 mult_30 1 = true := by decide +kernel
theorem region_30 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 8600962431838425 w)
    (a5 : 0 ≤ eval 8050723400104353 w)
    (a6 : 0 ≤ eval 10821160011134433 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_30 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_30 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_31 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 8600962431838425, 9431578019489634, 9150170671224927, 8314676002302114, 9699722508490599]
def mult_31 : Array ℕ := #[1, 5, 5, 1, 1, 5, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_31 : matrixOK simplex_31 rows_31 mult_31 1 = true := by decide +kernel
theorem region_31 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 8600962431838425 w)
    (a5 : 0 ≤ eval 9431578019489634 w)
    (a6 : 0 ≤ eval 9150170671224927 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_31 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_31 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_32 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 8600962431838425, 9712985366722401, 7479181331831391, 9150170671740897, 9699722507200674]
def mult_32 : Array ℕ := #[2, 10, 10, 2, 2, 5, 1, 10, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_32 : matrixOK simplex_32 rows_32 mult_32 2 = true := by decide +kernel
theorem region_32 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 8600962431838425 w)
    (a5 : 0 ≤ eval 9712985366722401 w)
    (a6 : 0 ≤ eval 7479181331831391 w)
    (a7 : 0 ≤ eval 9150170671740897 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_32 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_32 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_33 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 9721374512371239, 9722056337119069, 8587355976243423, 9431578018973664, 8314676002302114, 9699722508490599]
def mult_33 : Array ℕ := #[2, 10, 10, 2, 3, 15, 20, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_33 : matrixOK simplex_33 rows_33 mult_33 2 = true := by decide +kernel
theorem region_33 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9721374512371239 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8587355976243423 w)
    (a6 : 0 ≤ eval 9431578018973664 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_33 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_33 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_34 : Array ℕ := #[9721712657180514, 8864365294258272, 9150238317217887, 9721374512371239, 9722056337119069, 9150170671224927, 9721712739755874, 9699722508490599, 8868763323992160]
def mult_34 : Array ℕ := #[2, 10, 10, 2, 3, 15, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_34 : matrixOK simplex_34 rows_34 mult_34 2 = true := by decide +kernel
theorem region_34 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8864365294258272 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9721374512371239 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9150170671224927 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 8868763323992160 w)
    : Sparse w := by
  apply good_root_34 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_34 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_35 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 8600618834475230, 10249617942861471, 9721712739755874, 8314676002302114, 9699722507200674]
def mult_35 : Array ℕ := #[1, 5, 5, 1, 3, 2, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_35 : matrixOK simplex_35 rows_35 mult_35 1 = true := by decide +kernel
theorem region_35 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 8600618834475230 w)
    (a5 : 0 ≤ eval 10249617942861471 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_35 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_35 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_36 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 9436113504945953, 8868763323476190, 9431578019231649, 8314676002302114, 9699722508490599]
def mult_36 : Array ℕ := #[1, 5, 5, 1, 3, 10, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_36 : matrixOK simplex_36 rows_36 mult_36 1 = true := by decide +kernel
theorem region_36 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9436113504945953 w)
    (a5 : 0 ≤ eval 8868763323476190 w)
    (a6 : 0 ≤ eval 9431578019231649 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_36 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_36 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_37 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 9721374512371239, 8029076766202268, 9712985366722401, 8868763323734175, 8314676002302114, 9699722508490599]
def mult_37 : Array ℕ := #[1, 5, 5, 1, 3, 10, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_37 : matrixOK simplex_37 rows_37 mult_37 1 = true := by decide +kernel
theorem region_37 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9721374512371239 w)
    (a4 : 0 ≤ eval 8029076766202268 w)
    (a5 : 0 ≤ eval 9712985366722401 w)
    (a6 : 0 ≤ eval 8868763323734175 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_37 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_37 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_38 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8314337773627554, 9722056337119069, 9721712739755874, 8587355976243423, 9431578019231649, 9699722507200674]
def mult_38 : Array ℕ := #[2, 10, 10, 2, 3, 2, 15, 20, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_38 : matrixOK simplex_38 rows_38 mult_38 2 = true := by decide +kernel
theorem region_38 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 8587355976243423 w)
    (a7 : 0 ≤ eval 9431578019231649 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_38 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_38 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_39 : Array ℕ := #[9721712657180514, 8864365294000287, 9150238317217887, 9721374512371239, 9722056337119069, 9721712739755874, 9150170671740897, 9699722507200674, 8868763323734175]
def mult_39 : Array ℕ := #[2, 10, 10, 2, 3, 2, 15, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_39 : matrixOK simplex_39 rows_39 mult_39 2 = true := by decide +kernel
theorem region_39 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8864365294000287 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9721374512371239 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 9150170671740897 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8868763323734175 w)
    : Sparse w := by
  apply good_root_39 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_39 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_40 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9722056337119069, 9699378912417324, 9699378909837474, 8314676002302114, 9700066104563874]
def mult_40 : Array ℕ := #[4, 4, 20, 4, 6, 3, 3, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_40 : matrixOK simplex_40 rows_40 mult_40 4 = true := by decide +kernel
theorem region_40 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9699378912417324 w)
    (a6 : 0 ≤ eval 9699378909837474 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_40 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_40 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_41 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9722056337119069, 8577597811120365, 10271951771489946, 8314676002302114, 9699722507200674]
def mult_41 : Array ℕ := #[2, 2, 10, 2, 3, 3, 4, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_41 : matrixOK simplex_41 rows_41 mult_41 2 = true := by decide +kernel
theorem region_41 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8577597811120365 w)
    (a6 : 0 ≤ eval 10271951771489946 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_41 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_41 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_42 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9722056337119069, 9699378911127399, 8028389571475878, 8600962433128350, 9699722507200674]
def mult_42 : Array ℕ := #[2, 2, 10, 2, 3, 3, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_42 : matrixOK simplex_42 rows_42 mult_42 2 = true := by decide +kernel
theorem region_42 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9699378911127399 w)
    (a6 : 0 ≤ eval 8028389571475878 w)
    (a7 : 0 ≤ eval 8600962433128350 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_42 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_42 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_43 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9722056337119069, 10248587152061811, 8600962430548500, 8314676002302114, 9699722508490599]
def mult_43 : Array ℕ := #[2, 2, 10, 2, 3, 3, 4, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_43 : matrixOK simplex_43 rows_43 mult_43 2 = true := by decide +kernel
theorem region_43 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 10248587152061811 w)
    (a6 : 0 ≤ eval 8600962430548500 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_43 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_43 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_44 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9150101952010273, 9722743531845459, 9699378911127399, 8314676002302114, 9699722507200674]
def mult_44 : Array ℕ := #[1, 1, 5, 1, 15, 2, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_44 : matrixOK simplex_44 rows_44 mult_44 1 = true := by decide +kernel
theorem region_44 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9150101952010273 w)
    (a5 : 0 ≤ eval 9722743531845459 w)
    (a6 : 0 ≤ eval 9699378911127399 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_44 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_44 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_45 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 8314337773627554, 9985321744590440, 8051754190904013, 9699378911127399, 8314676002302114, 9699722508490599]
def mult_45 : Array ℕ := #[1, 1, 5, 1, 3, 2, 2, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_45 : matrixOK simplex_45 rows_45 mult_45 1 = true := by decide +kernel
theorem region_45 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9985321744590440 w)
    (a5 : 0 ≤ eval 8051754190904013 w)
    (a6 : 0 ≤ eval 9699378911127399 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_45 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_45 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_46 : Array ℕ := #[9721712657180514, 8578628685805790, 9150238317217887, 8314337773627554, 9150239390955551, 9721712739755874, 9699722508490594, 8314676002302114, 9699722507200674]
def mult_46 : Array ℕ := #[1, 1, 5, 1, 10, 2, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_46 : matrixOK simplex_46 rows_46 mult_46 1 = true := by decide +kernel
theorem region_46 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578628685805790 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8314337773627554 w)
    (a4 : 0 ≤ eval 9150239390955551 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 9699722508490594 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_46 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_46 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_47 : Array ℕ := #[9721712657180514, 9145772641749024, 9150238317217887, 8600280607090595, 8600962431838425, 10271264576763556, 8864227838019871, 8314676002302114, 9699722508490599]
def mult_47 : Array ℕ := #[1, 5, 5, 1, 2, 2, 2, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_47 : matrixOK simplex_47 rows_47 mult_47 1 = true := by decide +kernel
theorem region_47 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 8600280607090595 w)
    (a4 : 0 ≤ eval 8600962431838425 w)
    (a5 : 0 ≤ eval 10271264576763556 w)
    (a6 : 0 ≤ eval 8864227838019871 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_47 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_47 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_48 : Array ℕ := #[9721712657180514, 8578972283168985, 9150238317217887, 9150034306533346, 9722056337119069, 9699378911127399, 8315019598375384, 8314676002302114, 9699722508490599]
def mult_48 : Array ℕ := #[1, 1, 5, 5, 2, 2, 2, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_48 : matrixOK simplex_48 rows_48 mult_48 1 = true := by decide +kernel
theorem region_48 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9150034306533346 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9699378911127399 w)
    (a6 : 0 ≤ eval 8315019598375384 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_48 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_48 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_49 : Array ℕ := #[9721712657180514, 8292347624958114, 9700060737165474, 9436795329693783, 8313994176264354, 8886561667938266, 10249274344208361, 9150238317217824, 8314337773627554]
def mult_49 : Array ℕ := #[1, 1, 1, 1, 1, 3, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_49 : matrixOK simplex_49 rows_49 mult_49 1 = true := by decide +kernel
theorem region_49 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9436795329693783 w)
    (a4 : 0 ≤ eval 8313994176264354 w)
    (a5 : 0 ≤ eval 8886561667938266 w)
    (a6 : 0 ≤ eval 10249274344208361 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_49 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_49 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_50 : Array ℕ := #[9721712657180514, 8028738621413468, 9700060737165474, 9700404333238429, 8050385172719708, 9722056337119069, 9414117903702118, 9150103025748000, 8314676002302114]
def mult_50 : Array ℕ := #[1, 1, 1, 1, 1, 2, 2, 10, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_50 : matrixOK simplex_50 rows_50 mult_50 1 = true := by decide +kernel
theorem region_50 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8028738621413468 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9700404333238429 w)
    (a4 : 0 ≤ eval 8050385172719708 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 9414117903702118 w)
    (a7 : 0 ≤ eval 9150103025748000 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_50 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_50 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_51 : Array ℕ := #[9721712657180514, 8028738621413468, 9700060737165474, 9700404333238429, 8050385172719708, 9722056337119069, 9413779675027558, 9150238317217824, 8314337773627554]
def mult_51 : Array ℕ := #[1, 1, 1, 1, 1, 2, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_51 : matrixOK simplex_51 rows_51 mult_51 1 = true := by decide +kernel
theorem region_51 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8028738621413468 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 9700404333238429 w)
    (a4 : 0 ≤ eval 8050385172719708 w)
    (a5 : 0 ≤ eval 9722056337119069 w)
    (a6 : 0 ≤ eval 9413779675027558 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_51 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_51 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_52 : Array ℕ := #[9721712657180514, 8292347624958114, 9700060737165474, 8600618834475225, 9986347166701470, 7523167165630416, 10249274344208361, 9150238317217824, 8314337773627554]
def mult_52 : Array ℕ := #[1, 1, 1, 1, 1, 1, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_52 : matrixOK simplex_52 rows_52 mult_52 1 = true := by decide +kernel
theorem region_52 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 9986347166701470 w)
    (a5 : 0 ≤ eval 7523167165630416 w)
    (a6 : 0 ≤ eval 10249274344208361 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_52 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_52 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_53 : Array ℕ := #[9721712657180514, 8292347624958114, 9722050969720989, 9699722507200674, 9722056337119069, 7479863159159061, 9721712739755874, 9678070504609959, 8314337773627554]
def mult_53 : Array ℕ := #[4, 4, 2, 4, 6, 3, 4, 3, 4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_53 : matrixOK simplex_53 rows_53 mult_53 4 = true := by decide +kernel
theorem region_53 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9699722507200674 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 7479863159159061 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_53 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_53 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_54 : Array ℕ := #[9721712657180514, 8292685853632674, 9722050969720989, 8578966830594585, 9722056337119069, 8578290374535390, 9721712739755874, 9678070504609959, 8314676002302114]
def mult_54 : Array ℕ := #[2, 2, 1, 1, 3, 3, 4, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_54 : matrixOK simplex_54 rows_54 mult_54 2 = true := by decide +kernel
theorem region_54 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8578966830594585 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8578290374535390 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_54 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_54 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_55 : Array ℕ := #[9721712657180514, 8292347624958114, 9700060737165474, 8600618834475225, 8886561667938266, 10777174177335408, 8622270838355865, 9150238317217824, 8314337773627554]
def mult_55 : Array ℕ := #[1, 1, 1, 1, 3, 2, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_55 : matrixOK simplex_55 rows_55 mult_55 1 = true := by decide +kernel
theorem region_55 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 8886561667938266 w)
    (a5 : 0 ≤ eval 10777174177335408 w)
    (a6 : 0 ≤ eval 8622270838355865 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_55 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_55 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_56 : Array ℕ := #[9721712657180514, 6863320738834914, 9722050969720989, 8578966830594585, 9722056337119069, 9722050968430434, 9150103025748000, 9678070504609959, 8314676002302114]
def mult_56 : Array ℕ := #[2, 1, 1, 1, 3, 2, 20, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_56 : matrixOK simplex_56 rows_56 mult_56 2 = true := by decide +kernel
theorem region_56 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 6863320738834914 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8578966830594585 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9722050968430434 w)
    (a6 : 0 ≤ eval 9150103025748000 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_56 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_56 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_57 : Array ℕ := #[9721712657180514, 6863320738834914, 9722050969720989, 8578966830594585, 9722056337119069, 9721374511081314, 9150238317217824, 9678070504609959, 8314337773627554]
def mult_57 : Array ℕ := #[2, 1, 1, 1, 3, 2, 10, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_57 : matrixOK simplex_57 rows_57 mult_57 2 = true := by decide +kernel
theorem region_57 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 6863320738834914 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8578966830594585 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9721374511081314 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_57 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_57 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_58 : Array ℕ := #[9721712657180514, 8292347624958114, 9722050969720989, 8578966830594585, 9722056337119069, 9721712739755874, 8578966831884510, 10820478183806763, 8314337773627554]
def mult_58 : Array ℕ := #[2, 2, 1, 1, 3, 2, 3, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_58 : matrixOK simplex_58 rows_58 mult_58 2 = true := by decide +kernel
theorem region_58 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8578966830594585 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 8578966831884510 w)
    (a7 : 0 ≤ eval 10820478183806763 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_58 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_58 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_59 : Array ℕ := #[9721712657180514, 8028738621413468, 9700060737165474, 8600618834475225, 10249956170246116, 8622270838355865, 9414117903702118, 9150103025748000, 8314676002302114]
def mult_59 : Array ℕ := #[1, 1, 1, 1, 2, 2, 2, 10, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_59 : matrixOK simplex_59 rows_59 mult_59 1 = true := by decide +kernel
theorem region_59 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8028738621413468 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 10249956170246116 w)
    (a5 : 0 ≤ eval 8622270838355865 w)
    (a6 : 0 ≤ eval 9414117903702118 w)
    (a7 : 0 ≤ eval 9150103025748000 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_59 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_59 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_60 : Array ℕ := #[9721712657180514, 8028738621413468, 9700060737165474, 8600618834475225, 10249956170246116, 8622270838355865, 9413779675027558, 9150238317217824, 8314337773627554]
def mult_60 : Array ℕ := #[1, 1, 1, 1, 2, 2, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_60 : matrixOK simplex_60 rows_60 mult_60 1 = true := by decide +kernel
theorem region_60 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8028738621413468 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 10249956170246116 w)
    (a5 : 0 ≤ eval 8622270838355865 w)
    (a6 : 0 ≤ eval 9413779675027558 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_60 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_60 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_61 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 8600618834475225, 8599937009727395, 10822523660630103, 8863884241946601, 9150103025748000, 8314676002302114]
def mult_61 : Array ℕ := #[1, 1, 1, 1, 3, 2, 2, 10, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_61 : matrixOK simplex_61 rows_61 mult_61 1 = true := by decide +kernel
theorem region_61 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 8599937009727395 w)
    (a5 : 0 ≤ eval 10822523660630103 w)
    (a6 : 0 ≤ eval 8863884241946601 w)
    (a7 : 0 ≤ eval 9150103025748000 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_61 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_61 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_62 : Array ℕ := #[9721712657180514, 8578972283168985, 9700060737165474, 8600618834475225, 8599937009727395, 10822523660630103, 8863546013272041, 9150238317217824, 8314337773627554]
def mult_62 : Array ℕ := #[1, 1, 1, 1, 3, 2, 2, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_62 : matrixOK simplex_62 rows_62 mult_62 1 = true := by decide +kernel
theorem region_62 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578972283168985 w)
    (a2 : 0 ≤ eval 9700060737165474 w)
    (a3 : 0 ≤ eval 8600618834475225 w)
    (a4 : 0 ≤ eval 8599937009727395 w)
    (a5 : 0 ≤ eval 10822523660630103 w)
    (a6 : 0 ≤ eval 8863546013272041 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_62 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_62 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_63 : Array ℕ := #[9721712657180514, 8578290458421155, 9150238317217887, 9150307036432478, 9721374512371239, 9700060735875229, 8314337773627554, 8314676002302114, 9699722508490599]
def mult_63 : Array ℕ := #[1, 1, 5, 10, 2, 2, 2, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_63 : matrixOK simplex_63 rows_63 mult_63 1 = true := by decide +kernel
theorem region_63 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578290458421155 w)
    (a2 : 0 ≤ eval 9150238317217887 w)
    (a3 : 0 ≤ eval 9150307036432478 w)
    (a4 : 0 ≤ eval 9721374512371239 w)
    (a5 : 0 ≤ eval 9700060735875229 w)
    (a6 : 0 ≤ eval 8314337773627554 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722508490599 w)
    : Sparse w := by
  apply good_root_63 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_63 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_64 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9427248691935264, 10272279262788186, 8050390541407713, 9700060737165474, 9699722507200674, 8314676002302114]
def mult_64 : Array ℕ := #[1, 1, 5, 5, 1, 2, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_64 : matrixOK simplex_64 rows_64 mult_64 1 = true := by decide +kernel
theorem region_64 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9427248691935264 w)
    (a4 : 0 ≤ eval 10272279262788186 w)
    (a5 : 0 ≤ eval 8050390541407713 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_64 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_64 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_65 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9435780643669473, 8072719002637788, 10249950801558111, 8600280607090275, 9699722507200674, 8314676002302114]
def mult_65 : Array ℕ := #[1, 1, 5, 1, 1, 2, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_65 : matrixOK simplex_65 rows_65 mult_65 1 = true := by decide +kernel
theorem region_65 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9435780643669473 w)
    (a4 : 0 ≤ eval 8072719002637788 w)
    (a5 : 0 ≤ eval 10249950801558111 w)
    (a6 : 0 ≤ eval 8600280607090275 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_65 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_65 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_66 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 8600285974488675, 8051399857454103, 10821160011134433, 9150103025747937, 8314676002302114, 9700060735875549]
def mult_66 : Array ℕ := #[1, 5, 1, 1, 1, 2, 5, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_66 : matrixOK simplex_66 rows_66 mult_66 1 = true := by decide +kernel
theorem region_66 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8600285974488675 w)
    (a4 : 0 ≤ eval 8051399857454103 w)
    (a5 : 0 ≤ eval 10821160011134433 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_66 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_66 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_67 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 8600285974488675, 9431713310959584, 9150170671224927, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_67 : Array ℕ := #[1, 5, 1, 1, 5, 10, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_67 : matrixOK simplex_67 rows_67 mult_67 1 = true := by decide +kernel
theorem region_67 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8600285974488675 w)
    (a4 : 0 ≤ eval 9431713310959584 w)
    (a5 : 0 ≤ eval 9150170671224927 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_67 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_67 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_68 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 8600285974488675, 9713255949662301, 9150103025747937, 7479181331831391, 9150170671740897, 9700060735875549]
def mult_68 : Array ℕ := #[2, 10, 2, 2, 5, 10, 1, 10, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_68 : matrixOK simplex_68 rows_68 mult_68 2 = true := by decide +kernel
theorem region_68 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8600285974488675 w)
    (a4 : 0 ≤ eval 9713255949662301 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 7479181331831391 w)
    (a7 : 0 ≤ eval 9150170671740897 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_68 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_68 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_69 : Array ℕ := #[9722050885855389, 8292685853632674, 9722050969720989, 9722056337119069, 7478172014495076, 9677732274645474, 9700060737165474, 9721712739755874, 8314676002302114]
def mult_69 : Array ℕ := #[4, 4, 4, 6, 3, 3, 4, 2, 4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_69 : matrixOK simplex_69 rows_69 mult_69 4 = true := by decide +kernel
theorem region_69 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 7478172014495076 w)
    (a5 : 0 ≤ eval 9677732274645474 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 9721712739755874 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_69 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_69 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_70 : Array ℕ := #[9722050885855389, 8292685853632674, 9722050969720989, 9722056337119069, 7434524409371241, 10293598406681946, 9700060737165474, 8314676002302114, 9699722507200674]
def mult_70 : Array ℕ := #[2, 2, 2, 3, 3, 4, 2, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_70 : matrixOK simplex_70 rows_70 mult_70 2 = true := by decide +kernel
theorem region_70 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 7434524409371241 w)
    (a5 : 0 ≤ eval 10293598406681946 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_70 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_70 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_71 : Array ℕ := #[9722050885855389, 8292685853632674, 9722050969720989, 9722056337119069, 8577952144570275, 9700060737165474, 8622609068320350, 9699722507200674, 8006742936283878]
def mult_71 : Array ℕ := #[2, 2, 2, 3, 3, 2, 2, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_71 : matrixOK simplex_71 rows_71 mult_71 2 = true := by decide +kernel
theorem region_71 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8577952144570275 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 8622609068320350 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8006742936283878 w)
    : Sparse w := by
  apply good_root_71 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_71 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_72 : Array ℕ := #[9722050885855389, 9145772641749024, 9722050969720989, 9722056337119069, 8587085393303523, 9431713310443614, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_72 : Array ℕ := #[2, 10, 2, 3, 15, 20, 10, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_72 : matrixOK simplex_72 rows_72 mult_72 2 = true := by decide +kernel
theorem region_72 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8587085393303523 w)
    (a5 : 0 ≤ eval 9431713310443614 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_72 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_72 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_73 : Array ℕ := #[9722050885855389, 8292685853632674, 9722050969720989, 9722056337119069, 8577952144570275, 8577952145860200, 9721712739755874, 10822169328470748, 8314676002302114]
def mult_73 : Array ℕ := #[2, 2, 2, 3, 3, 1, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_73 : matrixOK simplex_73 rows_73 mult_73 2 = true := by decide +kernel
theorem region_73 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8577952144570275 w)
    (a5 : 0 ≤ eval 8577952145860200 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 10822169328470748 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_73 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_73 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_74 : Array ℕ := #[9722050885855389, 8864230002788322, 9722050969720989, 9722056337119069, 9150170671224927, 9150103025747937, 9722389197105624, 9700060737165474, 8868628032522210]
def mult_74 : Array ℕ := #[2, 10, 2, 3, 15, 10, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_74 : matrixOK simplex_74 rows_74 mult_74 2 = true := by decide +kernel
theorem region_74 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8864230002788322 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150170671224927 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 9722389197105624 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 8868628032522210 w)
    : Sparse w := by
  apply good_root_74 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_74 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_75 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9986003569338590, 8028062080177638, 9154636363728927, 9700060737165474, 9699722507200674, 8314676002302114]
def mult_75 : Array ℕ := #[1, 1, 5, 3, 2, 10, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_75 : matrixOK simplex_75 rows_75 mult_75 1 = true := by decide +kernel
theorem region_75 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9986003569338590 w)
    (a4 : 0 ≤ eval 8028062080177638 w)
    (a5 : 0 ≤ eval 9154636363728927 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_75 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_75 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_76 : Array ℕ := #[9722050885855389, 8292685853632674, 9722050969720989, 8578290373245155, 10865816933594583, 8577952144570275, 9700060737165474, 8314676002302114, 9699722507200674]
def mult_76 : Array ℕ := #[1, 1, 1, 3, 2, 2, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_76 : matrixOK simplex_76 rows_76 mult_76 1 = true := by decide +kernel
theorem region_76 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8578290373245155 w)
    (a4 : 0 ≤ eval 10865816933594583 w)
    (a5 : 0 ≤ eval 8577952144570275 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_76 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_76 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_77 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9986003569338590, 8050390541407713, 9145704979236897, 9722389198395549, 9699722507200674, 8314676002302114]
def mult_77 : Array ℕ := #[1, 1, 5, 3, 2, 5, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_77 : matrixOK simplex_77 rows_77 mult_77 1 = true := by decide +kernel
theorem region_77 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9986003569338590 w)
    (a4 : 0 ≤ eval 8050390541407713 w)
    (a5 : 0 ≤ eval 9145704979236897 w)
    (a6 : 0 ≤ eval 9722389198395549 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_77 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_77 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_78 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 8886223439263391, 10227622340328036, 9154636363728927, 8600280607090275, 9699722507200674, 8314676002302114]
def mult_78 : Array ℕ := #[1, 1, 5, 3, 2, 10, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_78 : matrixOK simplex_78 rows_78 mult_78 1 = true := by decide +kernel
theorem region_78 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 8886223439263391 w)
    (a4 : 0 ≤ eval 10227622340328036 w)
    (a5 : 0 ≤ eval 9154636363728927 w)
    (a6 : 0 ≤ eval 8600280607090275 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_78 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_78 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_79 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 8600618834475230, 10248941485511721, 9722389197105624, 9150103025747937, 8314676002302114, 9700060735875549]
def mult_79 : Array ℕ := #[1, 5, 1, 3, 2, 2, 5, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_79 : matrixOK simplex_79 rows_79 mult_79 1 = true := by decide +kernel
theorem region_79 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8600618834475230 w)
    (a4 : 0 ≤ eval 10248941485511721 w)
    (a5 : 0 ≤ eval 9722389197105624 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_79 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_79 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_80 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 8886223439263391, 10249950801558111, 9145704979236897, 8622609068320350, 9699722507200674, 8314676002302114]
def mult_80 : Array ℕ := #[1, 1, 5, 3, 2, 5, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_80 : matrixOK simplex_80 rows_80 mult_80 1 = true := by decide +kernel
theorem region_80 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 8886223439263391 w)
    (a4 : 0 ≤ eval 10249950801558111 w)
    (a5 : 0 ≤ eval 9145704979236897 w)
    (a6 : 0 ≤ eval 8622609068320350 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_80 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_80 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_81 : Array ℕ := #[9722050885855389, 6862982508869799, 8314337773627554, 9722056337119069, 11393378536757145, 8577952145860200, 9721712739755874, 8314676002302114, 9677732274645474]
def mult_81 : Array ℕ := #[2, 1, 2, 3, 2, 1, 1, 4, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_81 : matrixOK simplex_81 rows_81 mult_81 2 = true := by decide +kernel
theorem region_81 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 6862982508869799 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 11393378536757145 w)
    (a5 : 0 ≤ eval 8577952145860200 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9677732274645474 w)
    : Sparse w := by
  apply good_root_81 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_81 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_82 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 9436113504945953, 8868628032006240, 9431713310701599, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_82 : Array ℕ := #[1, 5, 1, 3, 10, 10, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_82 : matrixOK simplex_82 rows_82 mult_82 1 = true := by decide +kernel
theorem region_82 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9436113504945953 w)
    (a4 : 0 ≤ eval 8868628032006240 w)
    (a5 : 0 ≤ eval 9431713310701599 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_82 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_82 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_83 : Array ℕ := #[9722050885855389, 9145772641749024, 9722050969720989, 8028400308852518, 9713255949662301, 8868628032264225, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_83 : Array ℕ := #[1, 5, 1, 3, 10, 10, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_83 : matrixOK simplex_83 rows_83 mult_83 1 = true := by decide +kernel
theorem region_83 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 8028400308852518 w)
    (a4 : 0 ≤ eval 9713255949662301 w)
    (a5 : 0 ≤ eval 8868628032264225 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_83 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_83 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_84 : Array ℕ := #[9722050885855389, 6862982508869799, 9721712741046429, 9722056337119069, 8577952145860200, 9721712739755874, 9722389198395549, 9677732274645474, 6906962806208679]
def mult_84 : Array ℕ := #[2, 1, 1, 3, 1, 1, 2, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_84 : matrixOK simplex_84 rows_84 mult_84 2 = true := by decide +kernel
theorem region_84 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 6862982508869799 w)
    (a2 : 0 ≤ eval 9721712741046429 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8577952145860200 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 9722389198395549 w)
    (a7 : 0 ≤ eval 9677732274645474 w)
    (a8 : 0 ≤ eval 6906962806208679 w)
    : Sparse w := by
  apply good_root_84 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_84 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_85 : Array ℕ := #[9722050885855389, 9145772641749024, 8314337773627554, 9722056337119069, 9150103025747937, 9722389197105624, 8587085393303523, 9431713310701599, 9700060735875549]
def mult_85 : Array ℕ := #[2, 10, 2, 3, 10, 2, 15, 20, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_85 : matrixOK simplex_85 rows_85 mult_85 2 = true := by decide +kernel
theorem region_85 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150103025747937 w)
    (a5 : 0 ≤ eval 9722389197105624 w)
    (a6 : 0 ≤ eval 8587085393303523 w)
    (a7 : 0 ≤ eval 9431713310701599 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_85 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_85 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_86 : Array ℕ := #[9722050885855389, 8864230002530337, 9722050969720989, 9722056337119069, 9150103025747937, 9722389197105624, 9150170671740897, 9700060735875549, 8868628032264225]
def mult_86 : Array ℕ := #[2, 10, 2, 3, 10, 2, 15, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_86 : matrixOK simplex_86 rows_86 mult_86 2 = true := by decide +kernel
theorem region_86 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8864230002530337 w)
    (a2 : 0 ≤ eval 9722050969720989 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150103025747937 w)
    (a5 : 0 ≤ eval 9722389197105624 w)
    (a6 : 0 ≤ eval 9150170671740897 w)
    (a7 : 0 ≤ eval 9700060735875549 w)
    (a8 : 0 ≤ eval 8868628032264225 w)
    : Sparse w := by
  apply good_root_86 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_86 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_87 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 9700055369767074, 9700055367187224, 9150103025747937, 8314676002302114, 9700066104563874]
def mult_87 : Array ℕ := #[4, 4, 4, 6, 3, 3, 20, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_87 : matrixOK simplex_87 rows_87 mult_87 4 = true := by decide +kernel
theorem region_87 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700055369767074 w)
    (a5 : 0 ≤ eval 9700055367187224 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_87 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_87 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_88 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 7479170597034591, 11371055442925470, 8600280607090275, 9699722507200674, 8314676002302114]
def mult_88 : Array ℕ := #[2, 2, 2, 3, 3, 4, 2, 2, 4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_88 : matrixOK simplex_88 rows_88 mult_88 2 = true := by decide +kernel
theorem region_88 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 7479170597034591 w)
    (a5 : 0 ≤ eval 11371055442925470 w)
    (a6 : 0 ≤ eval 8600280607090275 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_88 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_88 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_89 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 8578950725819865, 10271275314140196, 9150103025747937, 8314676002302114, 9700060735875549]
def mult_89 : Array ℕ := #[2, 2, 2, 3, 3, 4, 10, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_89 : matrixOK simplex_89 rows_89 mult_89 2 = true := by decide +kernel
theorem region_89 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8578950725819865 w)
    (a5 : 0 ≤ eval 10271275314140196 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_89 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_89 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_90 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 9700055368477149, 8600280607090275, 9699722507200674, 6929285900040354, 9700066104563874]
def mult_90 : Array ℕ := #[2, 2, 2, 3, 3, 2, 2, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_90 : matrixOK simplex_90 rows_90 mult_90 2 = true := by decide +kernel
theorem region_90 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700055368477149 w)
    (a5 : 0 ≤ eval 8600280607090275 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 6929285900040354 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_90 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_90 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_91 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 9700055368477149, 9150103025747937, 8029066028825628, 8600285975778600, 9700060735875549]
def mult_91 : Array ℕ := #[2, 2, 2, 3, 3, 10, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_91 : matrixOK simplex_91 rows_91 mult_91 2 = true := by decide +kernel
theorem region_91 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700055368477149 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8029066028825628 w)
    (a7 : 0 ≤ eval 8600285975778600 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_91 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_91 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_92 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9722056337119069, 10249940066761311, 8600285973198750, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_92 : Array ℕ := #[2, 2, 2, 3, 3, 4, 10, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_92 : matrixOK simplex_92 rows_92 mult_92 2 = true := by decide +kernel
theorem region_92 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 10249940066761311 w)
    (a5 : 0 ≤ eval 8600285973198750 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_92 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_92 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_93 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 8600613467076830, 10821170745931233, 9700060737165474, 8873092651030560, 9699722507200674, 9700066104563874]
def mult_93 : Array ℕ := #[1, 1, 5, 3, 2, 1, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_93 : matrixOK simplex_93 rows_93 mult_93 1 = true := by decide +kernel
theorem region_93 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 8600613467076830 w)
    (a4 : 0 ≤ eval 10821170745931233 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 8873092651030560 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_93 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_93 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_94 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 8600613467076830, 10821170745931233, 9700055368477149, 8600280607090275, 9699722507200674, 8314676002302114]
def mult_94 : Array ℕ := #[1, 1, 1, 3, 2, 2, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_94 : matrixOK simplex_94 rows_94 mult_94 1 = true := by decide +kernel
theorem region_94 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8600613467076830 w)
    (a4 : 0 ≤ eval 10821170745931233 w)
    (a5 : 0 ≤ eval 9700055368477149 w)
    (a6 : 0 ≤ eval 8600280607090275 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_94 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_94 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_95 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9150237243480223, 9721390617145959, 9700055368477149, 9150103025747937, 8314676002302114, 9700060735875549]
def mult_95 : Array ℕ := #[1, 1, 1, 15, 2, 2, 5, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_95 : matrixOK simplex_95 rows_95 mult_95 1 = true := by decide +kernel
theorem region_95 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9150237243480223 w)
    (a4 : 0 ≤ eval 9721390617145959 w)
    (a5 : 0 ≤ eval 9700055368477149 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_95 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_95 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_96 : Array ℕ := #[9722050885855389, 8578295825819235, 8864222470621791, 8600613467076830, 10821170745931233, 8600280607090275, 9699722507200674, 8864560699296351, 8600285974488675]
def mult_96 : Array ℕ := #[1, 1, 1, 3, 2, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_96 : matrixOK simplex_96 rows_96 mult_96 1 = true := by decide +kernel
theorem region_96 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8864222470621791 w)
    (a3 : 0 ≤ eval 8600613467076830 w)
    (a4 : 0 ≤ eval 10821170745931233 w)
    (a5 : 0 ≤ eval 8600280607090275 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 8864560699296351 w)
    (a8 : 0 ≤ eval 8600285974488675 w)
    : Sparse w := by
  apply good_root_96 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_96 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_97 : Array ℕ := #[9722050885855389, 8578295825819235, 8314337773627554, 9985998201940190, 8050401276204513, 9700055368477149, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_97 : Array ℕ := #[1, 1, 1, 3, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_97 : matrixOK simplex_97 rows_97 mult_97 1 = true := by decide +kernel
theorem region_97 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9985998201940190 w)
    (a4 : 0 ≤ eval 8050401276204513 w)
    (a5 : 0 ≤ eval 9700055368477149 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_97 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_97 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_98 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9722056337119069, 9700060737165474, 9435780643669473, 9699722507200674, 7479170597034591, 9700066104563874]
def mult_98 : Array ℕ := #[2, 2, 10, 3, 2, 4, 2, 3, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_98 : matrixOK simplex_98 rows_98 mult_98 2 = true := by decide +kernel
theorem region_98 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9435780643669473 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 7479170597034591 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_98 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_98 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_99 : Array ℕ := #[9722050885855389, 8578295825819235, 8864222470621791, 9722056337119069, 9700060737165474, 9699722507200674, 8864560699296351, 8050390541407713, 9700066104563874]
def mult_99 : Array ℕ := #[2, 2, 2, 3, 2, 2, 2, 3, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_99 : matrixOK simplex_99 rows_99 mult_99 2 = true := by decide +kernel
theorem region_99 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8864222470621791 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8864560699296351 w)
    (a7 : 0 ≤ eval 8050390541407713 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_99 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_99 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_100 : Array ℕ := #[9722050885855389, 8578295825819235, 8864222470621791, 9722056337119069, 8600280607090275, 9699722507200674, 7479170597034591, 10249950801558111, 8600285974488675]
def mult_100 : Array ℕ := #[2, 2, 2, 3, 2, 2, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_100 : matrixOK simplex_100 rows_100 mult_100 2 = true := by decide +kernel
theorem region_100 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 8864222470621791 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8600280607090275 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 7479170597034591 w)
    (a7 : 0 ≤ eval 10249950801558111 w)
    (a8 : 0 ≤ eval 8600285974488675 w)
    : Sparse w := by
  apply good_root_100 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_100 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_101 : Array ℕ := #[9722050885855389, 8292685853632674, 9150170671482976, 9700066104563874, 9154568717993951, 9150103025747936, 9700060737165474, 8314676002302114, 9699722507200674]
def mult_101 : Array ℕ := #[1, 1, 5, 2, 10, 10, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_101 : matrixOK simplex_101 rows_101 mult_101 1 = true := by decide +kernel
theorem region_101 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150170671482976 w)
    (a3 : 0 ≤ eval 9700066104563874 w)
    (a4 : 0 ≤ eval 9154568717993951 w)
    (a5 : 0 ≤ eval 9150103025747936 w)
    (a6 : 0 ≤ eval 9700060737165474 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_101 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_101 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_102 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9699727875888994, 9154636363728927, 9700060737165474, 8314337773627234, 9699722507200674, 9150238317217888]
def mult_102 : Array ℕ := #[1, 1, 5, 2, 10, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_102 : matrixOK simplex_102 rows_102 mult_102 1 = true := by decide +kernel
theorem region_102 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9699727875888994 w)
    (a4 : 0 ≤ eval 9154636363728927 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 8314337773627234 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9150238317217888 w)
    : Sparse w := by
  apply good_root_102 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_102 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_103 : Array ℕ := #[9722050885855389, 8292685853632674, 9150170671482976, 9722056337119069, 9150103025747936, 9145772624971873, 9722050969720669, 8314676002302114, 9699722507200674]
def mult_103 : Array ℕ := #[1, 1, 5, 2, 10, 5, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_103 : matrixOK simplex_103 rows_103 mult_103 1 = true := by decide +kernel
theorem region_103 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150170671482976 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150103025747936 w)
    (a5 : 0 ≤ eval 9145772624971873 w)
    (a6 : 0 ≤ eval 9722050969720669 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_103 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_103 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_104 : Array ℕ := #[9722050885855389, 8292685853632674, 9150103025748000, 9722056337119069, 9145704979236897, 9722389198395549, 8314337773627234, 9699722507200674, 9150238317217888]
def mult_104 : Array ℕ := #[1, 1, 5, 2, 5, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_104 : matrixOK simplex_104 rows_104 mult_104 1 = true := by decide +kernel
theorem region_104 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292685853632674 w)
    (a2 : 0 ≤ eval 9150103025748000 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145704979236897 w)
    (a5 : 0 ≤ eval 9722389198395549 w)
    (a6 : 0 ≤ eval 8314337773627234 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9150238317217888 w)
    : Sparse w := by
  apply good_root_104 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_104 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_105 : Array ℕ := #[9722050885855389, 8028738621413153, 8314337773627554, 9699727875888994, 9154636363728927, 10249612572883231, 8600280607090275, 9699722507200674, 8314676002302114]
def mult_105 : Array ℕ := #[1, 1, 1, 2, 10, 2, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_105 : matrixOK simplex_105 rows_105 mult_105 1 = true := by decide +kernel
theorem region_105 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8028738621413153 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9699727875888994 w)
    (a4 : 0 ≤ eval 9154636363728927 w)
    (a5 : 0 ≤ eval 10249612572883231 w)
    (a6 : 0 ≤ eval 8600280607090275 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_105 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_105 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_106 : Array ℕ := #[9722050885855389, 8578628685805790, 8314337773627554, 9150104099485601, 9722389197105624, 9699722508490594, 9150103025747937, 8314676002302114, 9700060735875549]
def mult_106 : Array ℕ := #[1, 1, 1, 10, 2, 2, 5, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_106 : matrixOK simplex_106 rows_106 mult_106 1 = true := by decide +kernel
theorem region_106 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578628685805790 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9150104099485601 w)
    (a4 : 0 ≤ eval 9722389197105624 w)
    (a5 : 0 ≤ eval 9699722508490594 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060735875549 w)
    : Sparse w := by
  apply good_root_106 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_106 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_107 : Array ℕ := #[9722050885855389, 8028738621413153, 9413779675027873, 9699727875888994, 9154636363728927, 8600280607090275, 9699722507200674, 9414117903702433, 8050728770082593]
def mult_107 : Array ℕ := #[1, 1, 1, 2, 10, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_107 : matrixOK simplex_107 rows_107 mult_107 1 = true := by decide +kernel
theorem region_107 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8028738621413153 w)
    (a2 : 0 ≤ eval 9413779675027873 w)
    (a3 : 0 ≤ eval 9699727875888994 w)
    (a4 : 0 ≤ eval 9154636363728927 w)
    (a5 : 0 ≤ eval 8600280607090275 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9414117903702433 w)
    (a8 : 0 ≤ eval 8050728770082593 w)
    : Sparse w := by
  apply good_root_107 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_107 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_108 : Array ℕ := #[9722050885855389, 8028738621413153, 8314337773627554, 9722056337119069, 10249612572883231, 9145704979236897, 8622609068320350, 9699722507200674, 8314676002302114]
def mult_108 : Array ℕ := #[1, 1, 1, 2, 2, 5, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_108 : matrixOK simplex_108 rows_108 mult_108 1 = true := by decide +kernel
theorem region_108 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8028738621413153 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 10249612572883231 w)
    (a5 : 0 ≤ eval 9145704979236897 w)
    (a6 : 0 ≤ eval 8622609068320350 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_108 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_108 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_109 : Array ℕ := #[9722050885855389, 8028738621413153, 9413779675027873, 9722056337119069, 9145704979236897, 8622609068320350, 9699722507200674, 9414117903702433, 8050728770082593]
def mult_109 : Array ℕ := #[1, 1, 1, 2, 5, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_109 : matrixOK simplex_109 rows_109 mult_109 1 = true := by decide +kernel
theorem region_109 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8028738621413153 w)
    (a2 : 0 ≤ eval 9413779675027873 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145704979236897 w)
    (a5 : 0 ≤ eval 8622609068320350 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9414117903702433 w)
    (a8 : 0 ≤ eval 8050728770082593 w)
    : Sparse w := by
  apply good_root_109 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_109 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_110 : Array ℕ := #[9722050885855389, 9145772641749024, 8600280607090595, 8600285974488675, 10271941034113306, 8864227838019871, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_110 : Array ℕ := #[1, 5, 1, 2, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_110 : matrixOK simplex_110 rows_110 mult_110 1 = true := by decide +kernel
theorem region_110 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9145772641749024 w)
    (a2 : 0 ≤ eval 8600280607090595 w)
    (a3 : 0 ≤ eval 8600285974488675 w)
    (a4 : 0 ≤ eval 10271941034113306 w)
    (a5 : 0 ≤ eval 8864227838019871 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_110 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_110 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_111 : Array ℕ := #[9722050885855389, 8578295825819235, 9150169598003296, 9722056337119069, 9700055368477149, 8314343141025634, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_111 : Array ℕ := #[1, 1, 5, 2, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_111 : matrixOK simplex_111 rows_111 mult_111 1 = true := by decide +kernel
theorem region_111 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578295825819235 w)
    (a2 : 0 ≤ eval 9150169598003296 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9700055368477149 w)
    (a5 : 0 ≤ eval 8314343141025634 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_111 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_111 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_112 : Array ℕ := #[9722050885855389, 8292347624958114, 9427316337670176, 10271941034113626, 8050390541407713, 9700060737165474, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_112 : Array ℕ := #[1, 1, 5, 1, 2, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_112 : matrixOK simplex_112 rows_112 mult_112 1 = true := by decide +kernel
theorem region_112 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9427316337670176 w)
    (a3 : 0 ≤ eval 10271941034113626 w)
    (a4 : 0 ≤ eval 8050390541407713 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_112 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_112 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_113 : Array ℕ := #[9722050885855389, 8292347624958114, 9436118872344033, 8072380773963228, 10249950801558111, 8600280607090275, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_113 : Array ℕ := #[1, 1, 1, 1, 2, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_113 : matrixOK simplex_113 rows_113 mult_113 1 = true := by decide +kernel
theorem region_113 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9436118872344033 w)
    (a3 : 0 ≤ eval 8072380773963228 w)
    (a4 : 0 ≤ eval 10249950801558111 w)
    (a5 : 0 ≤ eval 8600280607090275 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_113 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_113 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_114 : Array ℕ := #[9722050885855389, 8292347624958114, 9986003569338590, 8028400308852198, 9154568717994015, 9700060737165474, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_114 : Array ℕ := #[1, 1, 3, 2, 10, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_114 : matrixOK simplex_114 rows_114 mult_114 1 = true := by decide +kernel
theorem region_114 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9986003569338590 w)
    (a3 : 0 ≤ eval 8028400308852198 w)
    (a4 : 0 ≤ eval 9154568717994015 w)
    (a5 : 0 ≤ eval 9700060737165474 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_114 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_114 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_115 : Array ℕ := #[9722050885855389, 8292347624958114, 9986003569338590, 8050390541407713, 9145772624971809, 9722050969720989, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_115 : Array ℕ := #[1, 1, 3, 2, 5, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_115 : matrixOK simplex_115 rows_115 mult_115 1 = true := by decide +kernel
theorem region_115 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9986003569338590 w)
    (a3 : 0 ≤ eval 8050390541407713 w)
    (a4 : 0 ≤ eval 9145772624971809 w)
    (a5 : 0 ≤ eval 9722050969720989 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_115 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_115 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_116 : Array ℕ := #[9722050885855389, 8292347624958114, 8886223439263391, 10227960569002596, 9154568717994015, 8600280607090275, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_116 : Array ℕ := #[1, 1, 3, 2, 10, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_116 : matrixOK simplex_116 rows_116 mult_116 1 = true := by decide +kernel
theorem region_116 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8886223439263391 w)
    (a3 : 0 ≤ eval 10227960569002596 w)
    (a4 : 0 ≤ eval 9154568717994015 w)
    (a5 : 0 ≤ eval 8600280607090275 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_116 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_116 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_117 : Array ℕ := #[9722050885855389, 8292347624958114, 8886223439263391, 10249950801558111, 9145772624971809, 8622270839645790, 9699722507200674, 9150238317217824, 8314337773627554]
def mult_117 : Array ℕ := #[1, 1, 3, 2, 5, 1, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_117 : matrixOK simplex_117 rows_117 mult_117 1 = true := by decide +kernel
theorem region_117 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8886223439263391 w)
    (a3 : 0 ≤ eval 10249950801558111 w)
    (a4 : 0 ≤ eval 9145772624971809 w)
    (a5 : 0 ≤ eval 8622270839645790 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_117 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_117 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_118 : Array ℕ := #[9722050885855389, 8292347624958114, 9414123271100513, 9158966764763103, 8600280607090275, 9699722507200674, 8622609068320350, 9678070503320034, 8314337773627554]
def mult_118 : Array ℕ := #[1, 1, 3, 10, 1, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_118 : matrixOK simplex_118 rows_118 mult_118 1 = true := by decide +kernel
theorem region_118 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9414123271100513 w)
    (a3 : 0 ≤ eval 9158966764763103 w)
    (a4 : 0 ≤ eval 8600280607090275 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8622609068320350 w)
    (a7 : 0 ≤ eval 9678070503320034 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_118 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_118 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_119 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 8600280607090275, 9699722507200674, 8622609068320350, 9141374578202721, 9722050969720989, 8314337773627554]
def mult_119 : Array ℕ := #[2, 2, 3, 2, 2, 2, 15, 4, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_119 : matrixOK simplex_119 rows_119 mult_119 2 = true := by decide +kernel
theorem region_119 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8600280607090275 w)
    (a4 : 0 ≤ eval 9699722507200674 w)
    (a5 : 0 ≤ eval 8622609068320350 w)
    (a6 : 0 ≤ eval 9141374578202721 w)
    (a7 : 0 ≤ eval 9722050969720989 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_119 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_119 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_120 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 8577952145860200, 9721712739755874, 8578628601919395, 9722050969720989, 9677732274645474, 8314337773627554]
def mult_120 : Array ℕ := #[2, 2, 3, 1, 1, 3, 4, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_120 : matrixOK simplex_120 rows_120 mult_120 2 = true := by decide +kernel
theorem region_120 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8577952145860200 w)
    (a4 : 0 ≤ eval 9721712739755874 w)
    (a5 : 0 ≤ eval 8578628601919395 w)
    (a6 : 0 ≤ eval 9722050969720989 w)
    (a7 : 0 ≤ eval 9677732274645474 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_120 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_120 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_121 : Array ℕ := #[9722050885855389, 8292347624958114, 8600275238402270, 10821847203280353, 9700060737165474, 8873025005295648, 9699722507200674, 9150238317217824, 9700066104563874]
def mult_121 : Array ℕ := #[1, 1, 3, 2, 1, 10, 1, 5, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_121 : matrixOK simplex_121 rows_121 mult_121 1 = true := by decide +kernel
theorem region_121 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8600275238402270 w)
    (a3 : 0 ≤ eval 10821847203280353 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 8873025005295648 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_121 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_121 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_122 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 9700060737165474, 9436118872344033, 9699722507200674, 9150238317217824, 7478494139685471, 9700066104563874]
def mult_122 : Array ℕ := #[2, 2, 3, 2, 4, 2, 10, 3, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_122 : matrixOK simplex_122 rows_122 mult_122 2 = true := by decide +kernel
theorem region_122 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9700060737165474 w)
    (a4 : 0 ≤ eval 9436118872344033 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 7478494139685471 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_122 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_122 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_123 : Array ℕ := #[9722050885855389, 8292347624958114, 9700066104563554, 9154568717994015, 9700060737165474, 8314337773627234, 9699722507200674, 9150238317217824, 9150170671482976]
def mult_123 : Array ℕ := #[1, 1, 2, 10, 1, 2, 1, 5, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_123 : matrixOK simplex_123 rows_123 mult_123 1 = true := by decide +kernel
theorem region_123 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9700066104563554 w)
    (a3 : 0 ≤ eval 9154568717994015 w)
    (a4 : 0 ≤ eval 9700060737165474 w)
    (a5 : 0 ≤ eval 8314337773627234 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9150170671482976 w)
    : Sparse w := by
  apply good_root_123 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_123 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_124 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 9145772624971809, 9722050969720989, 8314337773627234, 9699722507200674, 9150238317217824, 9150170671482976]
def mult_124 : Array ℕ := #[1, 1, 2, 5, 1, 2, 1, 5, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_124 : matrixOK simplex_124 rows_124 mult_124 1 = true := by decide +kernel
theorem region_124 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9145772624971809 w)
    (a4 : 0 ≤ eval 9722050969720989 w)
    (a5 : 0 ≤ eval 8314337773627234 w)
    (a6 : 0 ≤ eval 9699722507200674 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 9150170671482976 w)
    : Sparse w := by
  apply good_root_124 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_124 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_125 : Array ℕ := #[9722050885855389, 8292347624958114, 9436118872344033, 9436108136257948, 8600280607090275, 9699722507200674, 8886561667937951, 9414117903702433, 8314337773627554]
def mult_125 : Array ℕ := #[1, 1, 2, 2, 1, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_125 : matrixOK simplex_125 rows_125 mult_125 1 = true := by decide +kernel
theorem region_125 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9436118872344033 w)
    (a3 : 0 ≤ eval 9436108136257948 w)
    (a4 : 0 ≤ eval 8600280607090275 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8886561667937951 w)
    (a7 : 0 ≤ eval 9414117903702433 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_125 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_125 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_126 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 8864233206707876, 8886218071865311, 9699722507200674, 8886561667937951, 9414117903702433, 8314337773627554]
def mult_126 : Array ℕ := #[1, 1, 2, 1, 1, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_126 : matrixOK simplex_126 rows_126 mult_126 1 = true := by decide +kernel
theorem region_126 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8864233206707876 w)
    (a4 : 0 ≤ eval 8886218071865311 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8886561667937951 w)
    (a7 : 0 ≤ eval 9414117903702433 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_126 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_126 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_127 : Array ℕ := #[9722050885855389, 8578290458421155, 9150171744962528, 9722050969720989, 9700060735875229, 8314337773627554, 9150103025747937, 8314676002302114, 9700060737165474]
def mult_127 : Array ℕ := #[1, 1, 10, 2, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_127 : matrixOK simplex_127 rows_127 mult_127 1 = true := by decide +kernel
theorem region_127 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578290458421155 w)
    (a2 : 0 ≤ eval 9150171744962528 w)
    (a3 : 0 ≤ eval 9722050969720989 w)
    (a4 : 0 ≤ eval 9700060735875229 w)
    (a5 : 0 ≤ eval 8314337773627554 w)
    (a6 : 0 ≤ eval 9150103025747937 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700060737165474 w)
    : Sparse w := by
  apply good_root_127 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_127 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_128 : Array ℕ := #[9722056254564189, 9700060737165474, 8314337773627554, 8622265385781465, 9722056337119069, 8578285089732510, 9700066104563874, 9721369059796839, 8314676002302114]
def mult_128 : Array ℕ := #[1, 2, 2, 1, 3, 3, 4, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_128 : matrixOK simplex_128 rows_128 mult_128 2 = true := by decide +kernel
theorem region_128 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 8622265385781465 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8578285089732510 w)
    (a6 : 0 ≤ eval 9700066104563874 w)
    (a7 : 0 ≤ eval 9721369059796839 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_128 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_128 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_129 : Array ℕ := #[9722056254564189, 9700060737165474, 8292347624958114, 9699722507200674, 9722056337119069, 7523161714345941, 8292685853632674, 9721369059796839, 9700066104563874]
def mult_129 : Array ℕ := #[2, 4, 4, 4, 6, 3, 4, 3, 4]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_129 : matrixOK simplex_129 rows_129 mult_129 4 = true := by decide +kernel
theorem region_129 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9699722507200674 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 7523161714345941 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9721369059796839 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_129 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_129 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_130 : Array ℕ := #[9722056254564189, 9700060737165474, 6906619294021794, 8622265385781465, 9722056337119069, 8292685853632674, 11393045591594910, 9721369059796839, 8314676002302114]
def mult_130 : Array ℕ := #[1, 2, 1, 1, 3, 4, 2, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_130 : matrixOK simplex_130 rows_130 mult_130 2 = true := by decide +kernel
theorem region_130 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 6906619294021794 w)
    (a3 : 0 ≤ eval 8622265385781465 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8292685853632674 w)
    (a6 : 0 ≤ eval 11393045591594910 w)
    (a7 : 0 ≤ eval 9721369059796839 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_130 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_130 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_131 : Array ℕ := #[9722056254564189, 9700060737165474, 6906619294021794, 8622265385781465, 9722056337119069, 9678075955894434, 9721369059796839, 6907295751370914, 9722056253233314]
def mult_131 : Array ℕ := #[1, 2, 1, 1, 3, 2, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_131 : matrixOK simplex_131 rows_131 mult_131 2 = true := by decide +kernel
theorem region_131 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 6906619294021794 w)
    (a3 : 0 ≤ eval 8622265385781465 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 9678075955894434 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 6907295751370914 w)
    (a8 : 0 ≤ eval 9722056253233314 w)
    : Sparse w := by
  apply good_root_131 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_131 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_132 : Array ℕ := #[9722056254564189, 9700060737165474, 8292347624958114, 8622265385781465, 9722056337119069, 10777179628619883, 8292685853632674, 8622265387071390, 9700066104563874]
def mult_132 : Array ℕ := #[1, 2, 2, 1, 3, 1, 2, 3, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_132 : matrixOK simplex_132 rows_132 mult_132 2 = true := by decide +kernel
theorem region_132 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 8622265385781465 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 10777179628619883 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 8622265387071390 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_132 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_132 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_133 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 8578972283168985, 8006743102765473, 10865140308473313, 8292685853632674, 9699722507200674, 9154568701216800]
def mult_133 : Array ℕ := #[1, 5, 1, 1, 1, 2, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_133 : matrixOK simplex_133 rows_133 mult_133 1 = true := by decide +kernel
theorem region_133 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 8578972283168985 w)
    (a4 : 0 ≤ eval 8006743102765473 w)
    (a5 : 0 ≤ eval 10865140308473313 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_133 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_133 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_134 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 8578972283168985, 9435976049223522, 9150170671224927, 8292685853632674, 9699722508490599, 9154568701216800]
def mult_134 : Array ℕ := #[1, 5, 1, 1, 5, 10, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_134 : matrixOK simplex_134 rows_134 mult_134 1 = true := by decide +kernel
theorem region_134 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 8578972283168985 w)
    (a4 : 0 ≤ eval 9435976049223522 w)
    (a5 : 0 ≤ eval 9150170671224927 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_134 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_134 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_135 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 8578972283168985, 9721781426190177, 7435201034492511, 9150170671740897, 9699722507200674, 9154568701216800]
def mult_135 : Array ℕ := #[2, 10, 2, 2, 5, 1, 10, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_135 : matrixOK simplex_135 rows_135 mult_135 2 = true := by decide +kernel
theorem region_135 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 8578972283168985 w)
    (a4 : 0 ≤ eval 9721781426190177 w)
    (a5 : 0 ≤ eval 7435201034492511 w)
    (a6 : 0 ≤ eval 9150170671740897 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_135 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_135 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_136 : Array ℕ := #[9721712657180514, 9150238317217887, 9721374512371239, 9722056337119069, 8578559916775647, 9435976048707552, 8292685853632674, 9699722508490599, 9154568701216800]
def mult_136 : Array ℕ := #[2, 10, 2, 3, 15, 20, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_136 : matrixOK simplex_136 rows_136 mult_136 2 = true := by decide +kernel
theorem region_136 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 9721374512371239 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8578559916775647 w)
    (a5 : 0 ≤ eval 9435976048707552 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_136 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_136 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_137 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 8578628685805790, 10293598240200351, 9721712739755874, 8292685853632674, 9699722507200674, 9154568701216800]
def mult_137 : Array ℕ := #[1, 5, 1, 3, 2, 2, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_137 : matrixOK simplex_137 rows_137 mult_137 1 = true := by decide +kernel
theorem region_137 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 8578628685805790 w)
    (a4 : 0 ≤ eval 10293598240200351 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_137 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_137 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_138 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 9436113504945953, 8864365293742302, 9435976048965537, 8292685853632674, 9699722508490599, 9154568701216800]
def mult_138 : Array ℕ := #[1, 5, 1, 3, 10, 10, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_138 : matrixOK simplex_138 rows_138 mult_138 1 = true := by decide +kernel
theorem region_138 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9436113504945953 w)
    (a4 : 0 ≤ eval 8864365293742302 w)
    (a5 : 0 ≤ eval 9435976048965537 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_138 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_138 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_139 : Array ℕ := #[9721712657180514, 9150238317217887, 9721374512371239, 8007086617532828, 9721781426190177, 8864365294000287, 8292685853632674, 9699722508490599, 9154568701216800]
def mult_139 : Array ℕ := #[1, 5, 1, 3, 10, 10, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_139 : matrixOK simplex_139 rows_139 mult_139 1 = true := by decide +kernel
theorem region_139 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 9721374512371239 w)
    (a3 : 0 ≤ eval 8007086617532828 w)
    (a4 : 0 ≤ eval 9721781426190177 w)
    (a5 : 0 ≤ eval 8864365294000287 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_139 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_139 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_140 : Array ℕ := #[9721712657180514, 9150238317217887, 8292347624958114, 9722056337119069, 9721712739755874, 8578559916775647, 9435976048965537, 9699722507200674, 9154568701216800]
def mult_140 : Array ℕ := #[2, 10, 2, 3, 2, 15, 20, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_140 : matrixOK simplex_140 rows_140 mult_140 2 = true := by decide +kernel
theorem region_140 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9721712739755874 w)
    (a5 : 0 ≤ eval 8578559916775647 w)
    (a6 : 0 ≤ eval 9435976048965537 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_140 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_140 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_141 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 9145841361221664, 8599931641038750, 9700066104563874, 9721369059796839, 8314676002302114]
def mult_141 : Array ℕ := #[1, 1, 2, 3, 15, 3, 4, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_141 : matrixOK simplex_141 rows_141 mult_141 2 = true := by decide +kernel
theorem region_141 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145841361221664 w)
    (a5 : 0 ≤ eval 8599931641038750 w)
    (a6 : 0 ≤ eval 9700066104563874 w)
    (a7 : 0 ≤ eval 9721369059796839 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_141 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_141 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_142 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 9677388761168034, 8600962433128350, 9721369059796839, 8314676002302114, 9699722507200674]
def mult_142 : Array ℕ := #[1, 1, 2, 3, 3, 4, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_142 : matrixOK simplex_142 rows_142 mult_142 2 = true := by decide +kernel
theorem region_142 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9677388761168034 w)
    (a5 : 0 ≤ eval 8600962433128350 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_142 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_142 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_143 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 8534991987120030, 9699378909837474, 9721369059796839, 8314676002302114, 9700409701927074]
def mult_143 : Array ℕ := #[3, 3, 6, 9, 3, 4, 3, 6, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_143 : matrixOK simplex_143 rows_143 mult_143 6 = true := by decide +kernel
theorem region_143 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8534991987120030 w)
    (a5 : 0 ≤ eval 9699378909837474 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9700409701927074 w)
    : Sparse w := by
  apply good_root_143 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_143 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_144 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 8578285089732510, 9700066104563874, 9678075957184359, 9154499981744160, 8314676002302114]
def mult_144 : Array ℕ := #[1, 1, 2, 3, 3, 4, 1, 10, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_144 : matrixOK simplex_144 rows_144 mult_144 2 = true := by decide +kernel
theorem region_144 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8578285089732510 w)
    (a5 : 0 ≤ eval 9700066104563874 w)
    (a6 : 0 ≤ eval 9678075957184359 w)
    (a7 : 0 ≤ eval 9154499981744160 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_144 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_144 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_145 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 10249274426804191, 8622952581797790, 9145772641749024, 9721369059796839, 8314676002302114, 9699722507200674]
def mult_145 : Array ℕ := #[1, 1, 2, 3, 4, 20, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_145 : matrixOK simplex_145 rows_145 mult_145 2 = true := by decide +kernel
theorem region_145 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 10249274426804191 w)
    (a4 : 0 ≤ eval 8622952581797790 w)
    (a5 : 0 ≤ eval 9145772641749024 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_145 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_145 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_146 : Array ℕ := #[9722056254564189, 9722045517146589, 8292347624958114, 10293254724143071, 8578972284458910, 9721369059796839, 8292685853632674, 9699722507200674, 9154568701216800]
def mult_146 : Array ℕ := #[1, 1, 2, 3, 4, 1, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_146 : matrixOK simplex_146 rows_146 mult_146 2 = true := by decide +kernel
theorem region_146 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 10293254724143071 w)
    (a4 : 0 ≤ eval 8578972284458910 w)
    (a5 : 0 ≤ eval 9721369059796839 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_146 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_146 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_147 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9414123356276513, 9158966730692703, 9145772641749024, 9721369059796839, 8314676002302114, 9678075957184359]
def mult_147 : Array ℕ := #[1, 1, 2, 6, 20, 20, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_147 : matrixOK simplex_147 rows_147 mult_147 2 = true := by decide +kernel
theorem region_147 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9414123356276513 w)
    (a4 : 0 ≤ eval 9158966730692703 w)
    (a5 : 0 ≤ eval 9145772641749024 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9678075957184359 w)
    : Sparse w := by
  apply good_root_147 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_147 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_148 : Array ℕ := #[9722056254564189, 9722045517146589, 8292347624958114, 9436113504945953, 9150170671224927, 9721369059796839, 8292685853632674, 9678075957184359, 9154568701216800]
def mult_148 : Array ℕ := #[1, 1, 2, 6, 20, 1, 2, 1, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_148 : matrixOK simplex_148 rows_148 mult_148 2 = true := by decide +kernel
theorem region_148 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9436113504945953 w)
    (a4 : 0 ≤ eval 9150170671224927 w)
    (a5 : 0 ≤ eval 9721369059796839 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9678075957184359 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_148 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_148 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_149 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 9145772641749024, 9141374612273121, 9765349355845794, 8314676002302114, 9722056253233314]
def mult_149 : Array ℕ := #[1, 1, 2, 3, 20, 5, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_149 : matrixOK simplex_149 rows_149 mult_149 2 = true := by decide +kernel
theorem region_149 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145772641749024 w)
    (a5 : 0 ≤ eval 9141374612273121 w)
    (a6 : 0 ≤ eval 9765349355845794 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9722056253233314 w)
    : Sparse w := by
  apply good_root_149 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_149 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_150 : Array ℕ := #[9722056254564189, 9722045517146589, 8292347624958114, 9722056337119069, 9678075957184359, 9699722507200674, 8292685853632674, 8622265387071390, 9700066104563874]
def mult_150 : Array ℕ := #[1, 1, 2, 3, 1, 2, 2, 3, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_150 : matrixOK simplex_150 rows_150 mult_150 2 = true := by decide +kernel
theorem region_150 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9678075957184359 w)
    (a5 : 0 ≤ eval 9699722507200674 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 8622265387071390 w)
    (a8 : 0 ≤ eval 9700066104563874 w)
    : Sparse w := by
  apply good_root_150 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_150 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_151 : Array ℕ := #[9722056254564189, 9722045517146589, 8292347624958114, 9722056337119069, 9150170671740897, 9721369058506914, 8292685853632674, 9678075955894434, 9154568701216800]
def mult_151 : Array ℕ := #[1, 1, 2, 3, 5, 1, 2, 1, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_151 : matrixOK simplex_151 rows_151 mult_151 2 = true := by decide +kernel
theorem region_151 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150170671740897 w)
    (a5 : 0 ≤ eval 9721369058506914 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9678075955894434 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_151 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_151 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_152 : Array ℕ := #[9150170671487008, 9722050885834909, 8314337773627554, 9722056254523229, 9150170688002080, 9145772641749024, 9721712657160034, 8314676002302114, 9699722507200674]
def mult_152 : Array ℕ := #[5, 1, 1, 2, 10, 10, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_152 : matrixOK simplex_152 rows_152 mult_152 1 = true := by decide +kernel
theorem region_152 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671487008 w)
    (a1 : 0 ≤ eval 9722050885834909 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056254523229 w)
    (a4 : 0 ≤ eval 9150170688002080 w)
    (a5 : 0 ≤ eval 9145772641749024 w)
    (a6 : 0 ≤ eval 9721712657160034 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_152 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_152 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_153 : Array ℕ := #[9150170671487008, 9722050885834909, 8292347624958114, 9722056254523229, 9150170688002080, 9721712657160034, 8292685853632674, 9699722507200674, 9154568701216800]
def mult_153 : Array ℕ := #[5, 1, 1, 2, 10, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_153 : matrixOK simplex_153 rows_153 mult_153 1 = true := by decide +kernel
theorem region_153 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671487008 w)
    (a1 : 0 ≤ eval 9722050885834909 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056254523229 w)
    (a4 : 0 ≤ eval 9150170688002080 w)
    (a5 : 0 ≤ eval 9721712657160034 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_153 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_153 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_154 : Array ℕ := #[9150170671487008, 9722050885834909, 8314337773627554, 9722056337119069, 9145772641749024, 9150170654963744, 9721712739755874, 8314676002302114, 9699722507200674]
def mult_154 : Array ℕ := #[5, 1, 1, 2, 10, 5, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_154 : matrixOK simplex_154 rows_154 mult_154 1 = true := by decide +kernel
theorem region_154 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671487008 w)
    (a1 : 0 ≤ eval 9722050885834909 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145772641749024 w)
    (a5 : 0 ≤ eval 9150170654963744 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_154 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_154 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_155 : Array ℕ := #[9150170671487008, 9722050885834909, 8292347624958114, 9722056337119069, 9150170654963744, 9721712739755874, 8292685853632674, 9699722507200674, 9154568701216800]
def mult_155 : Array ℕ := #[5, 1, 1, 2, 5, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_155 : matrixOK simplex_155 rows_155 mult_155 1 = true := by decide +kernel
theorem region_155 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671487008 w)
    (a1 : 0 ≤ eval 9722050885834909 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9150170654963744 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_155 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_155 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_156 : Array ℕ := #[9722056254564189, 9722045517146589, 8314337773627554, 9722056337119069, 9145772641749024, 9721369059796839, 8578285088442595, 8051066916161633, 9699722507200674]
def mult_156 : Array ℕ := #[1, 1, 2, 4, 20, 1, 1, 2, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_156 : matrixOK simplex_156 rows_156 mult_156 2 = true := by decide +kernel
theorem region_156 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8314337773627554 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9145772641749024 w)
    (a5 : 0 ≤ eval 9721369059796839 w)
    (a6 : 0 ≤ eval 8578285088442595 w)
    (a7 : 0 ≤ eval 8051066916161633 w)
    (a8 : 0 ≤ eval 9699722507200674 w)
    : Sparse w := by
  apply good_root_156 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_156 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_157 : Array ℕ := #[9722056254564189, 9722045517146589, 8292347624958114, 9722056337119069, 9721369059796839, 8578285088442595, 8007086618822753, 9699722507200674, 9154568701216800]
def mult_157 : Array ℕ := #[1, 1, 2, 4, 1, 1, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_157 : matrixOK simplex_157 rows_157 mult_157 2 = true := by decide +kernel
theorem region_157 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8292347624958114 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 9721369059796839 w)
    (a5 : 0 ≤ eval 8578285088442595 w)
    (a6 : 0 ≤ eval 8007086618822753 w)
    (a7 : 0 ≤ eval 9699722507200674 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_157 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_157 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_158 : Array ℕ := #[9721712657180514, 9150238317217887, 8578290458421155, 8578972283168985, 10293254725432996, 8864227838019871, 8292685853632674, 9699722508490599, 9154568701216800]
def mult_158 : Array ℕ := #[1, 5, 1, 2, 2, 2, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_158 : matrixOK simplex_158 rows_158 mult_158 1 = true := by decide +kernel
theorem region_158 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9150238317217887 w)
    (a2 : 0 ≤ eval 8578290458421155 w)
    (a3 : 0 ≤ eval 8578972283168985 w)
    (a4 : 0 ≤ eval 10293254725432996 w)
    (a5 : 0 ≤ eval 8864227838019871 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9699722508490599 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_158 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_158 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_159 : Array ℕ := #[9722056254564189, 9722045517146589, 8578290458421155, 9722056337119069, 8292685853632674, 9721712655870109, 9721369059796839, 9678075957184359, 8314676002302114]
def mult_159 : Array ℕ := #[1, 1, 2, 4, 4, 4, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_159 : matrixOK simplex_159 rows_159 mult_159 2 = true := by decide +kernel
theorem region_159 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8578290458421155 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8292685853632674 w)
    (a5 : 0 ≤ eval 9721712655870109 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 9678075957184359 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_159 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_159 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_160 : Array ℕ := #[9722056254564189, 9722045517146589, 8578290458421155, 9722056337119069, 8864227838019871, 9721369059796839, 8578628687095715, 9678075957184359, 8886217986689311]
def mult_160 : Array ℕ := #[1, 1, 2, 4, 4, 1, 2, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_160 : matrixOK simplex_160 rows_160 mult_160 2 = true := by decide +kernel
theorem region_160 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9722045517146589 w)
    (a2 : 0 ≤ eval 8578290458421155 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8864227838019871 w)
    (a5 : 0 ≤ eval 9721369059796839 w)
    (a6 : 0 ≤ eval 8578628687095715 w)
    (a7 : 0 ≤ eval 9678075957184359 w)
    (a8 : 0 ≤ eval 8886217986689311 w)
    : Sparse w := by
  apply good_root_160 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_160 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_161 : Array ℕ := #[9721712657180514, 8578628687096030, 8578972283168985, 10293249272858596, 9722056337119069, 8292685853632674, 9150103025748000, 10271602721552356, 8314676002302114]
def mult_161 : Array ℕ := #[1, 1, 1, 1, 2, 2, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_161 : matrixOK simplex_161 rows_161 mult_161 1 = true := by decide +kernel
theorem region_161 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578628687096030 w)
    (a2 : 0 ≤ eval 8578972283168985 w)
    (a3 : 0 ≤ eval 10293249272858596 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8292685853632674 w)
    (a6 : 0 ≤ eval 9150103025748000 w)
    (a7 : 0 ≤ eval 10271602721552356 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_161 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_161 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_162 : Array ℕ := #[9721712657180514, 8578628687096030, 8578972283168985, 10293249272858596, 9722056337119069, 8292347624958114, 9150238317217824, 10271602721552356, 8314337773627554]
def mult_162 : Array ℕ := #[1, 1, 1, 1, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_162 : matrixOK simplex_162 rows_162 mult_162 1 = true := by decide +kernel
theorem region_162 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578628687096030 w)
    (a2 : 0 ≤ eval 8578972283168985 w)
    (a3 : 0 ≤ eval 10293249272858596 w)
    (a4 : 0 ≤ eval 9722056337119069 w)
    (a5 : 0 ≤ eval 8292347624958114 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 10271602721552356 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_162 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_162 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_163 : Array ℕ := #[9721712657180514, 9722050969720989, 8578966830594585, 7435206404471071, 11437020604130910, 8292685853632674, 9150103025748000, 9678070504609959, 8314676002302114]
def mult_163 : Array ℕ := #[2, 1, 1, 3, 4, 4, 20, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_163 : matrixOK simplex_163 rows_163 mult_163 2 = true := by decide +kernel
theorem region_163 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9722050969720989 w)
    (a2 : 0 ≤ eval 8578966830594585 w)
    (a3 : 0 ≤ eval 7435206404471071 w)
    (a4 : 0 ≤ eval 11437020604130910 w)
    (a5 : 0 ≤ eval 8292685853632674 w)
    (a6 : 0 ≤ eval 9150103025748000 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_163 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_163 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_164 : Array ℕ := #[9721712657180514, 9722050969720989, 8578966830594585, 7435206404471071, 11437020604130910, 8292347624958114, 9150238317217824, 9678070504609959, 8314337773627554]
def mult_164 : Array ℕ := #[2, 1, 1, 3, 4, 4, 10, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_164 : matrixOK simplex_164 rows_164 mult_164 2 = true := by decide +kernel
theorem region_164 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 9722050969720989 w)
    (a2 : 0 ≤ eval 8578966830594585 w)
    (a3 : 0 ≤ eval 7435206404471071 w)
    (a4 : 0 ≤ eval 11437020604130910 w)
    (a5 : 0 ≤ eval 8292347624958114 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 9678070504609959 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_164 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_164 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_165 : Array ℕ := #[9721712657180514, 8578628687096030, 9722050884544669, 8007092070107228, 10865134938494753, 8292685853632674, 9150103025748000, 10271602721552356, 8314676002302114]
def mult_165 : Array ℕ := #[1, 1, 1, 2, 2, 2, 10, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_165 : matrixOK simplex_165 rows_165 mult_165 1 = true := by decide +kernel
theorem region_165 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578628687096030 w)
    (a2 : 0 ≤ eval 9722050884544669 w)
    (a3 : 0 ≤ eval 8007092070107228 w)
    (a4 : 0 ≤ eval 10865134938494753 w)
    (a5 : 0 ≤ eval 8292685853632674 w)
    (a6 : 0 ≤ eval 9150103025748000 w)
    (a7 : 0 ≤ eval 10271602721552356 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_165 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_165 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_166 : Array ℕ := #[9721712657180514, 8578628687096030, 9722050884544669, 8007092070107228, 10865134938494753, 8292347624958114, 9150238317217824, 10271602721552356, 8314337773627554]
def mult_166 : Array ℕ := #[1, 1, 1, 2, 2, 2, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_166 : matrixOK simplex_166 rows_166 mult_166 1 = true := by decide +kernel
theorem region_166 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9721712657180514 w)
    (a1 : 0 ≤ eval 8578628687096030 w)
    (a2 : 0 ≤ eval 9722050884544669 w)
    (a3 : 0 ≤ eval 8007092070107228 w)
    (a4 : 0 ≤ eval 10865134938494753 w)
    (a5 : 0 ≤ eval 8292347624958114 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 10271602721552356 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_166 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_166 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_167 : Array ℕ := #[9722056254564189, 9700060737165474, 8622265385781465, 7478504959657951, 11393722048944030, 8292685853632674, 9150103025748000, 9721369059796839, 8314676002302114]
def mult_167 : Array ℕ := #[1, 2, 1, 3, 4, 4, 20, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_167 : matrixOK simplex_167 rows_167 mult_167 2 = true := by decide +kernel
theorem region_167 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 8622265385781465 w)
    (a3 : 0 ≤ eval 7478504959657951 w)
    (a4 : 0 ≤ eval 11393722048944030 w)
    (a5 : 0 ≤ eval 8292685853632674 w)
    (a6 : 0 ≤ eval 9150103025748000 w)
    (a7 : 0 ≤ eval 9721369059796839 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_167 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_167 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_168 : Array ℕ := #[9722056254564189, 9700060737165474, 8622265385781465, 7478504959657951, 11393722048944030, 8292347624958114, 9721369059796839, 9150238317217824, 8314337773627554]
def mult_168 : Array ℕ := #[1, 2, 1, 3, 4, 4, 1, 10, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_168 : matrixOK simplex_168 rows_168 mult_168 2 = true := by decide +kernel
theorem region_168 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 9700060737165474 w)
    (a2 : 0 ≤ eval 8622265385781465 w)
    (a3 : 0 ≤ eval 7478504959657951 w)
    (a4 : 0 ≤ eval 11393722048944030 w)
    (a5 : 0 ≤ eval 8292347624958114 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 9150238317217824 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_168 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_168 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_169 : Array ℕ := #[9722056254564189, 8578285091023075, 9722050884544669, 9722056337119069, 8292685853632674, 9150103025748000, 9721369059796839, 10821836383307873, 8314676002302114]
def mult_169 : Array ℕ := #[1, 1, 2, 4, 4, 20, 1, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_169 : matrixOK simplex_169 rows_169 mult_169 2 = true := by decide +kernel
theorem region_169 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 8578285091023075 w)
    (a2 : 0 ≤ eval 9722050884544669 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8292685853632674 w)
    (a5 : 0 ≤ eval 9150103025748000 w)
    (a6 : 0 ≤ eval 9721369059796839 w)
    (a7 : 0 ≤ eval 10821836383307873 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_169 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_169 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_170 : Array ℕ := #[9722056254564189, 8578285091023075, 9722050884544669, 9722056337119069, 8292347624958114, 9721369059796839, 9150238317217824, 10821836383307873, 8314337773627554]
def mult_170 : Array ℕ := #[1, 1, 2, 4, 4, 1, 10, 1, 2]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_170 : matrixOK simplex_170 rows_170 mult_170 2 = true := by decide +kernel
theorem region_170 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722056254564189 w)
    (a1 : 0 ≤ eval 8578285091023075 w)
    (a2 : 0 ≤ eval 9722050884544669 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8292347624958114 w)
    (a5 : 0 ≤ eval 9721369059796839 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 10821836383307873 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_170 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_170 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_171 : Array ℕ := #[9722050885855389, 8292347624958114, 8578295825819235, 8007419560115223, 10865140308473313, 9150103025747937, 8292685853632674, 9700060735875549, 9154568701216800]
def mult_171 : Array ℕ := #[1, 1, 1, 1, 2, 5, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_171 : matrixOK simplex_171 rows_171 mult_171 1 = true := by decide +kernel
theorem region_171 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 8007419560115223 w)
    (a4 : 0 ≤ eval 10865140308473313 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060735875549 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_171 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_171 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_172 : Array ℕ := #[9722050885855389, 8292347624958114, 8578295825819235, 9436111340693472, 9150170671224927, 9150103025747937, 8292685853632674, 9700060737165474, 9154568701216800]
def mult_172 : Array ℕ := #[1, 1, 1, 5, 10, 5, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_172 : matrixOK simplex_172 rows_172 mult_172 1 = true := by decide +kernel
theorem region_172 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 9436111340693472 w)
    (a4 : 0 ≤ eval 9150170671224927 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_172 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_172 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_173 : Array ℕ := #[9722050885855389, 8292347624958114, 8578295825819235, 9722052009130077, 9150103025747937, 7435201034492511, 9150170671740897, 9700060735875549, 9154568701216800]
def mult_173 : Array ℕ := #[2, 2, 2, 5, 10, 1, 10, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_173 : matrixOK simplex_173 rows_173 mult_173 2 = true := by decide +kernel
theorem region_173 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 9722052009130077 w)
    (a4 : 0 ≤ eval 9150103025747937 w)
    (a5 : 0 ≤ eval 7435201034492511 w)
    (a6 : 0 ≤ eval 9150170671740897 w)
    (a7 : 0 ≤ eval 9700060735875549 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_173 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_173 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_174 : Array ℕ := #[9722050885855389, 9722050969720989, 9722056337119069, 8578289333835747, 9436111340177502, 9150103025747937, 8292685853632674, 9700060737165474, 9154568701216800]
def mult_174 : Array ℕ := #[2, 2, 3, 15, 20, 10, 2, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_174 : matrixOK simplex_174 rows_174 mult_174 2 = true := by decide +kernel
theorem region_174 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9722050969720989 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8578289333835747 w)
    (a4 : 0 ≤ eval 9436111340177502 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_174 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_174 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_175 : Array ℕ := #[9722050885855389, 8292347624958114, 8578628685805790, 10292921782850601, 9722389197105624, 9150103025747937, 8292685853632674, 9700060735875549, 9154568701216800]
def mult_175 : Array ℕ := #[1, 1, 3, 2, 2, 5, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_175 : matrixOK simplex_175 rows_175 mult_175 1 = true := by decide +kernel
theorem region_175 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8578628685805790 w)
    (a3 : 0 ≤ eval 10292921782850601 w)
    (a4 : 0 ≤ eval 9722389197105624 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060735875549 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_175 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_175 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_176 : Array ℕ := #[9722050885855389, 8314337773627554, 7434868174505956, 11437358834096025, 9145772641749024, 8577952145860200, 9721712739755874, 8314676002302114, 9677732274645474]
def mult_176 : Array ℕ := #[2, 2, 3, 4, 20, 1, 1, 4, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_176 : matrixOK simplex_176 rows_176 mult_176 2 = true := by decide +kernel
theorem region_176 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8314337773627554 w)
    (a2 : 0 ≤ eval 7434868174505956 w)
    (a3 : 0 ≤ eval 11437358834096025 w)
    (a4 : 0 ≤ eval 9145772641749024 w)
    (a5 : 0 ≤ eval 8577952145860200 w)
    (a6 : 0 ≤ eval 9721712739755874 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 9677732274645474 w)
    : Sparse w := by
  apply good_root_176 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_176 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_177 : Array ℕ := #[9722050885855389, 8292347624958114, 7434868174505956, 11437358834096025, 8577952145860200, 9721712739755874, 8292685853632674, 9677732274645474, 9154568701216800]
def mult_177 : Array ℕ := #[2, 2, 3, 4, 1, 1, 4, 1, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_177 : matrixOK simplex_177 rows_177 mult_177 2 = true := by decide +kernel
theorem region_177 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 7434868174505956 w)
    (a3 : 0 ≤ eval 11437358834096025 w)
    (a4 : 0 ≤ eval 8577952145860200 w)
    (a5 : 0 ≤ eval 9721712739755874 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9677732274645474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_177 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_177 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_178 : Array ℕ := #[9722050885855389, 8292347624958114, 9436113504945953, 8864230002272352, 9436111340435487, 9150103025747937, 8292685853632674, 9700060737165474, 9154568701216800]
def mult_178 : Array ℕ := #[1, 1, 3, 10, 10, 5, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_178 : matrixOK simplex_178 rows_178 mult_178 1 = true := by decide +kernel
theorem region_178 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9436113504945953 w)
    (a3 : 0 ≤ eval 8864230002272352 w)
    (a4 : 0 ≤ eval 9436111340435487 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_178 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_178 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_179 : Array ℕ := #[9722050885855389, 9722050969720989, 8006410160183078, 9722052009130077, 8864230002530337, 9150103025747937, 8292685853632674, 9700060737165474, 9154568701216800]
def mult_179 : Array ℕ := #[1, 1, 3, 10, 10, 5, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_179 : matrixOK simplex_179 rows_179 mult_179 1 = true := by decide +kernel
theorem region_179 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 9722050969720989 w)
    (a2 : 0 ≤ eval 8006410160183078 w)
    (a3 : 0 ≤ eval 9722052009130077 w)
    (a4 : 0 ≤ eval 8864230002530337 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_179 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_179 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_180 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 9150103025747937, 9722389197105624, 8578289333835747, 9436111340435487, 9700060735875549, 9154568701216800]
def mult_180 : Array ℕ := #[2, 2, 3, 10, 2, 15, 20, 2, 10]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_180 : matrixOK simplex_180 rows_180 mult_180 2 = true := by decide +kernel
theorem region_180 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9150103025747937 w)
    (a4 : 0 ≤ eval 9722389197105624 w)
    (a5 : 0 ≤ eval 8578289333835747 w)
    (a6 : 0 ≤ eval 9436111340435487 w)
    (a7 : 0 ≤ eval 9700060735875549 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_180 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_180 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_181 : Array ℕ := #[9722050885855389, 8314337773627554, 8578295825819235, 10293931182782746, 9145772641749024, 9721712657160034, 8578290457130915, 8314676002302114, 10271602721552671]
def mult_181 : Array ℕ := #[1, 1, 2, 2, 10, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_181 : matrixOK simplex_181 rows_181 mult_181 1 = true := by decide +kernel
theorem region_181 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8314337773627554 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 10293931182782746 w)
    (a4 : 0 ≤ eval 9145772641749024 w)
    (a5 : 0 ≤ eval 9721712657160034 w)
    (a6 : 0 ≤ eval 8578290457130915 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 10271602721552671 w)
    : Sparse w := by
  apply good_root_181 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_181 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_182 : Array ℕ := #[9722050885855389, 8292347624958114, 8578295825819235, 10293931182782746, 9721712657160034, 8578290457130915, 8292685853632674, 10271602721552671, 9154568701216800]
def mult_182 : Array ℕ := #[1, 1, 2, 2, 1, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_182 : matrixOK simplex_182 rows_182 mult_182 1 = true := by decide +kernel
theorem region_182 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 10293931182782746 w)
    (a4 : 0 ≤ eval 9721712657160034 w)
    (a5 : 0 ≤ eval 8578290457130915 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 10271602721552671 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_182 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_182 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_183 : Array ℕ := #[9722050885855389, 8314337773627554, 9722056337119069, 9145772641749024, 8006410160183078, 10865473168459868, 8578290457130915, 8314676002302114, 10271602721552671]
def mult_183 : Array ℕ := #[1, 1, 2, 10, 1, 1, 1, 2, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_183 : matrixOK simplex_183 rows_183 mult_183 1 = true := by decide +kernel
theorem region_183 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8314337773627554 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 9145772641749024 w)
    (a4 : 0 ≤ eval 8006410160183078 w)
    (a5 : 0 ≤ eval 10865473168459868 w)
    (a6 : 0 ≤ eval 8578290457130915 w)
    (a7 : 0 ≤ eval 8314676002302114 w)
    (a8 : 0 ≤ eval 10271602721552671 w)
    : Sparse w := by
  apply good_root_183 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_183 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_184 : Array ℕ := #[9722050885855389, 8292347624958114, 9722056337119069, 8006410160183078, 10865473168459868, 8578290457130915, 8292685853632674, 10271602721552671, 9154568701216800]
def mult_184 : Array ℕ := #[1, 1, 2, 1, 1, 1, 2, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_184 : matrixOK simplex_184 rows_184 mult_184 1 = true := by decide +kernel
theorem region_184 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8292347624958114 w)
    (a2 : 0 ≤ eval 9722056337119069 w)
    (a3 : 0 ≤ eval 8006410160183078 w)
    (a4 : 0 ≤ eval 10865473168459868 w)
    (a5 : 0 ≤ eval 8578290457130915 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 10271602721552671 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_184 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_184 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_185 : Array ℕ := #[9722050885855389, 8578290458421155, 8578295825819235, 10293931182782746, 8864227838019871, 9150103025747937, 8292685853632674, 9700060737165474, 9154568701216800]
def mult_185 : Array ℕ := #[1, 1, 2, 2, 2, 5, 1, 1, 5]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_185 : matrixOK simplex_185 rows_185 mult_185 1 = true := by decide +kernel
theorem region_185 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9722050885855389 w)
    (a1 : 0 ≤ eval 8578290458421155 w)
    (a2 : 0 ≤ eval 8578295825819235 w)
    (a3 : 0 ≤ eval 10293931182782746 w)
    (a4 : 0 ≤ eval 8864227838019871 w)
    (a5 : 0 ≤ eval 9150103025747937 w)
    (a6 : 0 ≤ eval 8292685853632674 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 9154568701216800 w)
    : Sparse w := by
  apply good_root_185 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_185 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_186 : Array ℕ := #[9150170671745056, 9722056251942749, 9150169598003296, 9722056337119069, 8292685853632674, 9150103025748000, 9721712655869794, 9700060737165474, 8314676002302114]
def mult_186 : Array ℕ := #[5, 1, 5, 2, 2, 10, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_186 : matrixOK simplex_186 rows_186 mult_186 1 = true := by decide +kernel
theorem region_186 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671745056 w)
    (a1 : 0 ≤ eval 9722056251942749 w)
    (a2 : 0 ≤ eval 9150169598003296 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8292685853632674 w)
    (a5 : 0 ≤ eval 9150103025748000 w)
    (a6 : 0 ≤ eval 9721712655869794 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_186 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_186 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_187 : Array ℕ := #[9150170671745056, 9722056251942749, 9150169598003296, 9722056337119069, 8292347624958114, 9721712655869794, 9150238317217824, 9700060737165474, 8314337773627554]
def mult_187 : Array ℕ := #[5, 1, 5, 2, 2, 1, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_187 : matrixOK simplex_187 rows_187 mult_187 1 = true := by decide +kernel
theorem region_187 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671745056 w)
    (a1 : 0 ≤ eval 9722056251942749 w)
    (a2 : 0 ≤ eval 9150169598003296 w)
    (a3 : 0 ≤ eval 9722056337119069 w)
    (a4 : 0 ≤ eval 8292347624958114 w)
    (a5 : 0 ≤ eval 9721712655869794 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_187 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_187 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_188 : Array ℕ := #[9150170671745056, 9722050884544669, 9150171744962528, 9722050969720989, 8292685853632674, 9150103025748000, 9721712655869794, 9700060737165474, 8314676002302114]
def mult_188 : Array ℕ := #[5, 1, 10, 2, 2, 10, 1, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_188 : matrixOK simplex_188 rows_188 mult_188 1 = true := by decide +kernel
theorem region_188 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671745056 w)
    (a1 : 0 ≤ eval 9722050884544669 w)
    (a2 : 0 ≤ eval 9150171744962528 w)
    (a3 : 0 ≤ eval 9722050969720989 w)
    (a4 : 0 ≤ eval 8292685853632674 w)
    (a5 : 0 ≤ eval 9150103025748000 w)
    (a6 : 0 ≤ eval 9721712655869794 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 8314676002302114 w)
    : Sparse w := by
  apply good_root_188 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_188 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

def rows_189 : Array ℕ := #[9150170671745056, 9722050884544669, 9150171744962528, 9722050969720989, 8292347624958114, 9721712655869794, 9150238317217824, 9700060737165474, 8314337773627554]
def mult_189 : Array ℕ := #[5, 1, 10, 2, 2, 1, 5, 1, 1]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem inverse_189 : matrixOK simplex_189 rows_189 mult_189 1 = true := by decide +kernel
theorem region_189 (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (a0 : 0 ≤ eval 9150170671745056 w)
    (a1 : 0 ≤ eval 9722050884544669 w)
    (a2 : 0 ≤ eval 9150171744962528 w)
    (a3 : 0 ≤ eval 9722050969720989 w)
    (a4 : 0 ≤ eval 8292347624958114 w)
    (a5 : 0 ≤ eval 9721712655869794 w)
    (a6 : 0 ≤ eval 9150238317217824 w)
    (a7 : 0 ≤ eval 9700060737165474 w)
    (a8 : 0 ≤ eval 8314337773627554 w)
    : Sparse w := by
  apply good_root_189 w (W160LinearMeaning.reconstruct _ _ _ _ w inverse_189 hm ?_)
  intro i
  fin_cases i <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8

end W160NineRouting
