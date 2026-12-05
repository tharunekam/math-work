import OMAStatements.S_mo_515627

namespace OMA.TspRecovery

open OMA.S_mo_515627

/-- The uniform endpoint-oracle program; tour mode emits the removed pivot first. -/
def program (tour : Bool) : List Instruction := [
  -- Natural register 0 initially contains the input order. The active-list and output buffers have separate addresses above it.
  -- start at 0
  .nset 1 0,
  .nset 2 1,
  .nset 20 (if tour then 1 else 0),
  .nset 21 64,
  .nplus 4 0 21,
  .nplus 5 4 0,
  .nminus 3 0 2,
  .nminus 6 0 20,
  .nset 7 0,
  .nset 18 0,
  .nset 19 1,
  .rconst 0 0,
  .rconst 1 1,
  .rconst 2 3,
  .rconst 3 0,
  .rconst 5 1,
  .rconst 7 6,
  .branchN 20 1 20 18,
  -- The last original vertex is the cycle pivot. Its label is emitted first.
  -- tour_start at 18
  .nstore 5 3,
  .nset 18 1,
  -- Initialize the array of distinct original labels and copy the active size into a real register.
  -- initialize at 20
  .branchN 6 7 26 21,
  -- initialize_body at 21
  .nplus 9 4 7,
  .nstore 9 7,
  .nplus 7 7 2,
  .rplus 3 3 1,
  .branchN 1 1 20 20,
  -- Three times one plus the sum of squared weights bounds every effective weight, including the cycle-pivot correction.
  -- bound_start at 26
  .nset 7 0,
  -- bound_i at 27
  .branchN 0 7 37 28,
  -- bound_j_start at 28
  .nset 8 0,
  -- bound_j at 29
  .branchN 0 8 35 30,
  -- bound_term at 30
  .readWeight 11 7 8,
  .rtimes 11 11 11,
  .rplus 5 5 11,
  .nplus 8 8 2,
  .branchN 1 1 29 29,
  -- bound_i_next at 35
  .nplus 7 7 2,
  .branchN 1 1 27 27,
  -- bound_done at 37
  .rtimes 4 2 5,
  .rplus 4 4 1,
  -- Each iteration emits one optimal-path vertex. The surviving endpoint label stays fixed after the first query.
  -- outer at 39
  .branchN 6 2 109 40,
  -- matrix at 40
  .rtimes 6 7 3,
  .rplus 6 6 1,
  .rtimes 6 6 4,
  .nset 7 0,
  -- matrix_i at 44
  .branchN 6 7 83 45,
  -- matrix_i_body at 45
  .nplus 9 4 7,
  .nload 10 9,
  .nset 8 0,
  -- matrix_j at 48
  .branchN 6 8 81 49,
  -- matrix_j_body at 49
  .nplus 9 4 8,
  .nload 11 9,
  .readWeight 8 10 11,
  .branchN 20 1 57 53,
  -- pair_cycle at 53
  .readWeight 11 3 10,
  .rminus 8 8 11,
  .readWeight 11 3 11,
  .rminus 8 8 11,
  -- pair_end at 57
  .branchN 19 1 58 78,
  -- Use the original effective weights for each new query, with the previous label as the pivot and the fixed terminal as the pin.
  -- pin at 58
  .readWeight 9 16 10,
  .branchN 20 1 64 60,
  -- left_cycle at 60
  .readWeight 11 3 16,
  .rminus 9 9 11,
  .readWeight 11 3 10,
  .rminus 9 9 11,
  -- left_end at 64
  .readWeight 10 16 11,
  .branchN 20 1 70 66,
  -- right_cycle at 66
  .readWeight 11 3 16,
  .rminus 10 10 11,
  .readWeight 11 3 11,
  .rminus 10 10 11,
  -- right_end at 70
  .rminus 8 8 9,
  .rminus 8 8 10,
  .branchN 10 15 73 75,
  -- left_le at 73
  .branchN 15 10 74 75,
  -- left_eq at 74
  .rplus 8 8 6,
  -- right_cmp at 75
  .branchN 11 15 76 78,
  -- right_le at 76
  .branchN 15 11 77 78,
  -- right_eq at 77
  .rplus 8 8 6,
  -- entry at 78
  .queryEntry 7 8 8,
  .nplus 8 8 2,
  .branchN 1 1 48 48,
  -- matrix_i_next at 81
  .nplus 7 7 2,
  .branchN 1 1 44 44,
  -- ask at 83
  .ask 6 12 13,
  .nplus 9 4 12,
  .nload 10 9,
  .nplus 9 4 13,
  .nload 11 9,
  .branchN 19 1 92 89,
  -- first_query at 89
  .nplus 15 11 1,
  .nset 19 0,
  .branchN 1 1 97 97,
  -- which at 92
  .branchN 10 15 93 97,
  -- which_le at 93
  .branchN 15 10 94 97,
  -- select_right at 94
  .nplus 14 13 1,
  .nplus 16 11 1,
  .branchN 1 1 99 99,
  -- select_left at 97
  .nplus 14 12 1,
  .nplus 16 10 1,
  -- Append the selected label and remove it by exchanging its active-array slot with the last slot.
  -- remove at 99
  .nplus 9 5 18,
  .nstore 9 16,
  .nplus 18 18 2,
  .nminus 6 6 2,
  .rminus 3 3 1,
  .nplus 9 4 6,
  .nload 17 9,
  .nplus 9 4 14,
  .nstore 9 17,
  .branchN 1 1 39 39,
  -- final_vertex at 109
  .nload 17 4,
  .nplus 9 5 18,
  .nstore 9 17,
  .nset 21 32,
  .nplus 7 0 1,
  -- Copy positions at least 32 before overwriting the finite control registers.
  -- copy_high at 114
  .branchN 7 21 120 115,
  -- copy_one at 115
  .nminus 7 7 2,
  .nplus 9 5 7,
  .nload 17 9,
  .nstore 7 17,
  .branchN 1 1 114 114,
  -- Prepare all source addresses first. Overwriting a register with its own indirect load is then safe for all 32 final outputs.
  -- copy_low at 120
  .nplus 31 5 1,
  .nset 30 1,
  .nset 0 0,
  .nplus 0 31 0,
  .nset 1 1,
  .nplus 1 31 1,
  .nset 2 2,
  .nplus 2 31 2,
  .nset 3 3,
  .nplus 3 31 3,
  .nset 4 4,
  .nplus 4 31 4,
  .nset 5 5,
  .nplus 5 31 5,
  .nset 6 6,
  .nplus 6 31 6,
  .nset 7 7,
  .nplus 7 31 7,
  .nset 8 8,
  .nplus 8 31 8,
  .nset 9 9,
  .nplus 9 31 9,
  .nset 10 10,
  .nplus 10 31 10,
  .nset 11 11,
  .nplus 11 31 11,
  .nset 12 12,
  .nplus 12 31 12,
  .nset 13 13,
  .nplus 13 31 13,
  .nset 14 14,
  .nplus 14 31 14,
  .nset 15 15,
  .nplus 15 31 15,
  .nset 16 16,
  .nplus 16 31 16,
  .nset 17 17,
  .nplus 17 31 17,
  .nset 18 18,
  .nplus 18 31 18,
  .nset 19 19,
  .nplus 19 31 19,
  .nset 20 20,
  .nplus 20 31 20,
  .nset 21 21,
  .nplus 21 31 21,
  .nset 22 22,
  .nplus 22 31 22,
  .nset 23 23,
  .nplus 23 31 23,
  .nset 24 24,
  .nplus 24 31 24,
  .nset 25 25,
  .nplus 25 31 25,
  .nset 26 26,
  .nplus 26 31 26,
  .nset 27 27,
  .nplus 27 31 27,
  .nset 28 28,
  .nplus 28 31 28,
  .nset 29 29,
  .nplus 29 31 29,
  .nplus 31 29 30,
  .nplus 31 31 30,
  .nplus 30 29 30,
  .nload 0 0,
  .nload 1 1,
  .nload 2 2,
  .nload 3 3,
  .nload 4 4,
  .nload 5 5,
  .nload 6 6,
  .nload 7 7,
  .nload 8 8,
  .nload 9 9,
  .nload 10 10,
  .nload 11 11,
  .nload 12 12,
  .nload 13 13,
  .nload 14 14,
  .nload 15 15,
  .nload 16 16,
  .nload 17 17,
  .nload 18 18,
  .nload 19 19,
  .nload 20 20,
  .nload 21 21,
  .nload 22 22,
  .nload 23 23,
  .nload 24 24,
  .nload 25 25,
  .nload 26 26,
  .nload 27 27,
  .nload 28 28,
  .nload 29 29,
  .nload 30 30,
  .nload 31 31]

theorem program_length (tour : Bool) : (program tour).length = 217 := by
  cases tour <;> rfl

end OMA.TspRecovery
