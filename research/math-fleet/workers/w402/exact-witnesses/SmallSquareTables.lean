import SmallSquareKernel
import Mathlib.Tactic.FinCases

namespace W402.ShortCycleBound.DefectCount

private def table8e0 : ℕ → SmallRow
  | 0 => ⟨[(1, 3), (2, 6)], 4, [3, 5], [.square 3 1, .square 3 2, .square 3 1, .back 0, .back 0, .back 0, .square 3 2, .square 5 6]⟩
  | 1 => ⟨[(1, 3)], 2, [1, 3], [.square 3 1, .back 1, .back 1, .back 1, .square 1 3, .square 3 4, .back 0, .square 1 0]⟩
  | 2 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 2, .back 2, .back 2, .square 2 1, .square 4 5, .square 2 0]⟩
  | 3 => ⟨[(1, 5)], 2, [1, 3], [.back 2, .back 3, .back 3, .back 3, .square 1 5, .square 3 4, .square 1 5, .square 1 0]⟩
  | 4 => ⟨[(1, 7), (2, 4)], 3, [2, 4], [.square 2 1, .square 4 2, .back 4, .back 4, .back 4, .square 2 4, .square 4 5, .square 2 1]⟩
  | 5 => ⟨[(1, 7)], 2, [1, 3], [.square 1 7, .back 5, .back 5, .back 5, .back 4, .square 3 4, .square 1 7, .square 1 0]⟩
  | 6 => ⟨[], 1, [0, 2], [.back 6, .back 6, .back 6, .back 1, .square 2 3, .back 3, .square 0 7, .back 5]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e0 : Excluded 8 0 :=
  exclude_of_checked (count := 7) (root := 6) table8e0 (by decide) rfl (by decide +kernel)

private def table8e1 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (3, 5)], 4, [3, 5], [.square 3 2, .square 3 2, .square 5 3, .back 0, .back 0, .back 0, .square 3 5, .square 5 6]⟩
  | 1 => ⟨[(0, 2)], 3, [2, 4], [.square 2 1, .square 2 0, .back 1, .back 1, .back 1, .back 0, .square 4 5, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (2, 6)], 3, [2, 4], [.square 2 1, .square 4 0, .back 2, .back 2, .back 2, .square 2 6, .square 4 5, .square 2 6]⟩
  | 3 => ⟨[(0, 4)], 2, [1, 3], [.square 3 4, .back 3, .back 3, .back 3, .square 1 0, .square 3 4, .back 2, .square 1 0]⟩
  | 4 => ⟨[(0, 6), (3, 5)], 4, [3, 5], [.square 5 6, .square 3 2, .square 5 3, .back 4, .back 4, .back 4, .square 3 5, .square 5 6]⟩
  | 5 => ⟨[(0, 6)], 5, [4, 6], [.square 6 7, .square 6 0, .square 4 3, .back 4, .back 5, .back 5, .back 5, .square 6 0]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e1 : Excluded 8 1 :=
  exclude_of_checked (count := 7) (root := 6) table8e1 (by decide) rfl (by decide +kernel)

private def table8e2 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 0, .back 0, .back 0, .square 2 1, .square 4 5, .square 2 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 6, [5, 7], [.square 5 4, .square 7 0, .square 7 1, .square 5 4, .square 7 0, .back 2, .back 2, .back 2]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 7, [0, 6], [.back 4, .square 6 0, .square 0 1, .square 0 1, .square 6 5, .square 0 6, .back 4, .back 4]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e2 : Excluded 8 2 :=
  exclude_of_checked (count := 7) (root := 6) table8e2 (by decide) rfl (by decide +kernel)

private def table8e3 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 7, [0, 6], [.back 0, .square 0 2, .square 0 1, .square 0 2, .square 6 5, .square 0 1, .back 0, .back 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 2, .back 2, .back 2, .square 1 0, .square 3 4, .square 1 7, .square 1 0]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 4, .back 4, .back 4, .square 1 3, .square 3 4, .square 1 0, .square 1 0]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e3 : Excluded 8 3 :=
  exclude_of_checked (count := 7) (root := 6) table8e3 (by decide) rfl (by decide +kernel)

private def table8e4 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 0, .back 0, .back 0, .square 2 1, .square 4 5, .square 2 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 2, .back 2, .back 2, .square 1 0, .square 3 4, .square 1 7, .square 1 0]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 4, .back 4, .back 4, .square 1 3, .square 3 4, .square 1 0, .square 1 0]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e4 : Excluded 8 4 :=
  exclude_of_checked (count := 7) (root := 6) table8e4 (by decide) rfl (by decide +kernel)

private def table8e5 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 0, .back 0, .back 0, .square 2 1, .square 4 5, .square 2 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 2, .back 2, .back 2, .square 1 0, .square 3 4, .square 1 7, .square 1 0]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 4, .back 4, .back 4, .square 1 3, .square 3 4, .square 1 0, .square 1 0]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e5 : Excluded 8 5 :=
  exclude_of_checked (count := 7) (root := 6) table8e5 (by decide) rfl (by decide +kernel)

private def table8e6 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 0, .back 0, .back 0, .square 2 1, .square 4 5, .square 2 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 2, .back 2, .back 2, .square 1 0, .square 3 4, .square 1 7, .square 1 0]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 4, .back 4, .back 4, .square 1 3, .square 3 4, .square 1 0, .square 1 0]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e6 : Excluded 8 6 :=
  exclude_of_checked (count := 7) (root := 6) table8e6 (by decide) rfl (by decide +kernel)

private def table8e7 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 0, .back 0, .back 0, .square 2 1, .square 4 5, .square 2 0]⟩
  | 1 => ⟨[(0, 2)], 1, [0, 2], [.back 1, .back 1, .back 1, .square 0 2, .square 2 3, .back 0, .square 0 7, .square 2 0]⟩
  | 2 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 2, .back 2, .back 2, .square 1 0, .square 3 4, .square 1 7, .square 1 0]⟩
  | 3 => ⟨[(0, 4)], 1, [0, 2], [.back 3, .back 3, .back 3, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 2]⟩
  | 4 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 4, .back 4, .back 4, .square 1 3, .square 3 4, .square 1 0, .square 1 0]⟩
  | 5 => ⟨[(0, 6)], 1, [0, 2], [.back 5, .back 5, .back 5, .back 4, .square 2 3, .square 0 6, .square 0 7, .square 0 6]⟩
  | 6 => ⟨[], 0, [1, 7], [.back 6, .back 6, .back 1, .square 1 2, .back 3, .square 7 6, .back 5, .back 6]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8e7 : Excluded 8 7 :=
  exclude_of_checked (count := 7) (root := 6) table8e7 (by decide) rfl (by decide +kernel)

private def table9e9 : ℕ → SmallRow
  | 0 => ⟨[(0, 2), (1, 5), (3, 8), (4, 6), (7, 8)], 8, [3, 7], [.square 3 2, .square 3 2, .square 7 0, .back 0, .square 7 6, .square 3 4, .square 3 4, .back 0, .back 0]⟩
  | 1 => ⟨[(0, 2), (1, 5), (3, 8), (4, 8), (7, 8)], 6, [5, 7], [.square 5 1, .square 7 0, .square 5 1, .square 5 4, .square 7 8, .back 1, .back 1, .back 1, .square 5 4]⟩
  | 2 => ⟨[(0, 2), (1, 5), (3, 8), (7, 8)], 4, [3, 5], [.square 3 2, .square 3 2, .square 5 1, .back 2, .back 2, .back 2, .back 0, .square 3 8, .back 1]⟩
  | 3 => ⟨[(0, 2), (1, 5), (3, 8)], 7, [0, 6], [.back 3, .square 0 2, .square 0 1, .square 0 2, .square 6 5, .square 0 1, .back 3, .back 3, .back 2]⟩
  | 4 => ⟨[(0, 2), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 4, .back 4, .back 4, .square 2 1, .square 4 5, .square 2 0, .back 3]⟩
  | 5 => ⟨[(0, 2), (1, 8), (3, 5), (4, 8)], 8, [1, 4], [.square 1 2, .back 5, .square 1 0, .square 1 2, .back 5, .square 4 3, .square 4 5, .square 1 0, .back 5]⟩
  | 6 => ⟨[(0, 2), (1, 8), (3, 5)], 4, [3, 5], [.square 3 2, .square 3 2, .square 5 3, .back 6, .back 6, .back 6, .square 3 5, .square 5 6, .back 5]⟩
  | 7 => ⟨[(0, 2), (1, 8)], 3, [2, 4], [.square 2 1, .square 2 0, .back 7, .back 7, .back 7, .back 6, .square 4 5, .square 2 0, .square 2 1]⟩
  | 8 => ⟨[(0, 2)], 1, [0, 2], [.back 8, .back 8, .back 8, .square 0 2, .square 2 3, .back 4, .square 0 7, .square 2 0, .back 7]⟩
  | 9 => ⟨[(0, 4), (1, 7), (2, 8), (3, 5), (6, 8)], 8, [2, 6], [.square 2 1, .square 6 7, .back 9, .square 6 5, .square 2 3, .square 2 3, .back 9, .square 2 1, .back 9]⟩
  | 10 => ⟨[(0, 4), (1, 7), (2, 8), (3, 8), (6, 8)], 5, [4, 6], [.square 6 7, .square 4 0, .square 4 3, .square 6 8, .back 10, .back 10, .back 10, .square 4 0, .square 4 3]⟩
  | 11 => ⟨[(0, 4), (1, 7), (2, 8), (6, 8)], 3, [2, 4], [.square 2 1, .square 4 0, .back 11, .back 11, .back 11, .back 9, .square 2 8, .square 2 1, .back 10]⟩
  | 12 => ⟨[(0, 4), (1, 7), (2, 8)], 6, [5, 7], [.square 5 4, .square 7 0, .square 7 1, .square 5 4, .square 7 0, .back 12, .back 12, .back 12, .back 11]⟩
  | 13 => ⟨[(0, 4), (1, 7)], 2, [1, 3], [.square 1 7, .back 13, .back 13, .back 13, .square 1 0, .square 3 4, .square 1 7, .square 1 0, .back 12]⟩
  | 14 => ⟨[(0, 4), (1, 8), (2, 8), (3, 5), (6, 8)], 7, [0, 6], [.back 14, .square 6 8, .square 0 1, .square 0 4, .square 6 5, .square 0 4, .back 14, .back 14, .square 0 1]⟩
  | 15 => ⟨[(0, 4), (1, 8), (2, 8), (3, 5)], 6, [5, 7], [.square 5 4, .square 7 0, .square 5 3, .square 5 4, .square 5 3, .back 15, .back 15, .back 15, .back 14]⟩
  | 16 => ⟨[(0, 4), (1, 8), (3, 5)], 2, [1, 3], [.square 3 4, .back 16, .back 16, .back 16, .square 1 0, .square 3 4, .square 3 5, .square 1 0, .back 15]⟩
  | 17 => ⟨[(0, 4), (1, 8)], 3, [2, 4], [.square 2 1, .square 4 0, .back 17, .back 17, .back 17, .back 16, .square 4 5, .square 4 0, .square 2 1]⟩
  | 18 => ⟨[(0, 4)], 1, [0, 2], [.back 18, .back 18, .back 18, .square 0 4, .square 2 3, .square 0 4, .square 0 7, .back 13, .back 17]⟩
  | 19 => ⟨[(0, 6), (1, 3), (2, 8), (4, 6), (5, 8)], 7, [0, 6], [.back 19, .square 6 0, .square 0 1, .square 0 1, .square 0 6, .square 0 6, .back 19, .back 19, .square 6 5]⟩
  | 20 => ⟨[(0, 6), (1, 3), (2, 8), (4, 6)], 5, [4, 6], [.square 4 6, .square 4 3, .square 4 3, .square 6 4, .back 20, .back 20, .back 20, .square 4 6, .back 19]⟩
  | 21 => ⟨[(0, 6), (1, 3), (2, 8)], 4, [3, 5], [.square 3 1, .square 3 2, .square 3 1, .back 21, .back 21, .back 21, .back 20, .square 5 6, .square 3 2]⟩
  | 22 => ⟨[(0, 6), (1, 3)], 2, [1, 3], [.square 3 1, .back 22, .back 22, .back 22, .square 1 3, .square 3 4, .square 1 0, .square 1 0, .back 21]⟩
  | 23 => ⟨[(0, 6), (1, 8), (2, 4), (3, 7), (5, 8)], 8, [1, 5], [.square 5 6, .back 23, .square 5 4, .square 1 2, .square 1 2, .back 23, .square 1 0, .square 1 0, .back 23]⟩
  | 24 => ⟨[(0, 6), (1, 8), (2, 8), (3, 7), (5, 8)], 4, [3, 5], [.square 3 7, .square 3 2, .square 5 8, .back 24, .back 24, .back 24, .square 3 7, .square 5 6, .square 3 2]⟩
  | 25 => ⟨[(0, 6), (1, 8), (3, 7), (5, 8)], 2, [1, 3], [.square 3 7, .back 25, .back 25, .back 25, .back 23, .square 1 8, .square 1 0, .square 1 0, .back 24]⟩
  | 26 => ⟨[(0, 6), (1, 8), (3, 7)], 5, [4, 6], [.square 6 7, .square 6 0, .square 4 3, .square 6 7, .back 26, .back 26, .back 26, .square 4 3, .back 25]⟩
  | 27 => ⟨[(0, 6), (1, 8)], 7, [0, 6], [.back 27, .square 6 0, .square 0 1, .back 26, .square 6 5, .square 0 6, .back 27, .back 27, .square 0 1]⟩
  | 28 => ⟨[(0, 6)], 1, [0, 2], [.back 28, .back 28, .back 28, .back 22, .square 2 3, .square 0 6, .square 0 7, .square 0 6, .back 27]⟩
  | 29 => ⟨[(0, 2), (0, 8), (1, 5)], 3, [2, 4], [.square 2 1, .square 2 0, .back 29, .back 29, .back 29, .square 2 1, .square 4 5, .square 2 0, .square 2 0]⟩
  | 30 => ⟨[(0, 2), (0, 8)], 1, [0, 2], [.back 30, .back 30, .back 30, .square 0 2, .square 2 3, .back 29, .square 0 7, .square 2 0, .square 2 0]⟩
  | 31 => ⟨[(0, 8), (1, 7), (2, 4), (3, 8)], 8, [0, 3], [.back 31, .square 0 7, .square 0 1, .back 31, .square 3 2, .square 3 4, .square 0 7, .square 0 1, .back 31]⟩
  | 32 => ⟨[(0, 8), (1, 7), (2, 4)], 3, [2, 4], [.square 2 1, .square 4 2, .back 32, .back 32, .back 32, .square 2 4, .square 4 5, .square 2 1, .back 31]⟩
  | 33 => ⟨[(0, 8), (1, 8), (2, 4), (3, 7), (5, 8)], 6, [5, 7], [.square 5 8, .square 5 8, .square 5 4, .square 5 4, .square 7 3, .back 33, .back 33, .back 33, .square 7 0]⟩
  | 34 => ⟨[(0, 8), (1, 8), (2, 4), (3, 7)], 5, [4, 6], [.square 6 7, .square 4 2, .square 4 3, .square 4 2, .back 34, .back 34, .back 34, .square 4 3, .back 33]⟩
  | 35 => ⟨[(0, 8), (1, 8), (2, 4)], 3, [2, 4], [.square 2 1, .square 4 2, .back 35, .back 35, .back 35, .square 2 4, .square 4 5, .back 34, .square 2 1]⟩
  | 36 => ⟨[(0, 8), (2, 4)], 1, [0, 2], [.back 36, .back 36, .back 36, .square 2 4, .square 2 3, .square 2 4, .square 0 7, .back 32, .back 35]⟩
  | 37 => ⟨[(0, 8), (1, 3), (2, 6), (4, 8), (5, 7)], 8, [0, 4], [.back 37, .square 4 3, .square 0 1, .square 0 1, .back 37, .square 0 7, .square 0 7, .square 4 5, .back 37]⟩
  | 38 => ⟨[(0, 8), (1, 3), (2, 6), (4, 8), (5, 8)], 7, [0, 6], [.back 38, .square 6 2, .square 0 1, .square 0 1, .square 0 8, .square 0 8, .back 38, .back 38, .square 6 5]⟩
  | 39 => ⟨[(0, 8), (1, 3), (2, 6), (4, 8)], 5, [4, 6], [.square 4 8, .square 4 3, .square 4 3, .square 6 2, .back 39, .back 39, .back 39, .back 37, .back 38]⟩
  | 40 => ⟨[(0, 8), (1, 3), (2, 6)], 4, [3, 5], [.square 3 1, .square 3 2, .square 3 1, .back 40, .back 40, .back 40, .square 3 2, .square 5 6, .back 39]⟩
  | 41 => ⟨[(0, 8), (1, 3), (1, 8), (2, 6)], 4, [3, 5], [.square 3 1, .square 3 2, .square 3 1, .back 41, .back 41, .back 41, .square 3 2, .square 5 6, .square 3 1]⟩
  | 42 => ⟨[(0, 8), (1, 8), (2, 6)], 3, [2, 4], [.square 2 1, .back 41, .back 42, .back 42, .back 42, .square 2 6, .square 4 5, .square 2 6, .square 2 1]⟩
  | 43 => ⟨[(0, 8), (2, 6)], 1, [0, 2], [.back 43, .back 43, .back 43, .back 40, .square 2 3, .square 2 6, .square 0 7, .square 2 6, .back 42]⟩
  | 44 => ⟨[(0, 8)], 2, [1, 3], [.back 30, .back 44, .back 44, .back 44, .back 36, .square 3 4, .back 43, .square 1 0, .square 1 0]⟩
  | 45 => ⟨[], 0, [1, 7], [.back 45, .back 45, .back 8, .square 1 2, .back 18, .square 7 6, .back 28, .back 45, .back 44]⟩
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case9e9 : Excluded 9 9 :=
  exclude_of_checked (count := 46) (root := 45) table9e9 (by decide) rfl (by decide +kernel)

theorem labelled_eight (z : Fin 8) : Excluded 8 z.val := by
  fin_cases z
  · exact case8e0
  · exact case8e1
  · exact case8e2
  · exact case8e3
  · exact case8e4
  · exact case8e5
  · exact case8e6
  · exact case8e7

theorem labelled_nine : Excluded 9 9 := case9e9

end W402.ShortCycleBound.DefectCount

#print axioms W402.ShortCycleBound.DefectCount.labelled_eight
#print axioms W402.ShortCycleBound.DefectCount.labelled_nine
