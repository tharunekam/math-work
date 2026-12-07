module
public import PrefixLeaf057
public import PrefixMerge017
public import PrefixMerge026
public import PrefixMerge030
public import PrefixMerge032
public import PrefixMerge034

@[expose] public section
namespace Erdos28.PrefixCutoff
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cut16_27307 : feasible 46 16 ⟨[14, 13, 11, 9, 7, 5, 3, 1, 0], 27307, 536870911, 16, 0⟩ = false := closeJoin (fuel := 45) (n := 16) (p := ⟨[14, 13, 11, 9, 7, 5, 3, 1, 0], 27307, 536870911, 16, 0⟩) cut17_92843 (Or.inr cut17_27307)
theorem cut15_27307 : feasible 47 15 ⟨[14, 13, 11, 9, 7, 5, 3, 1, 0], 27307, 536870911, 16, 0⟩ = false := closeJoin (fuel := 46) (n := 15) (p := ⟨[14, 13, 11, 9, 7, 5, 3, 1, 0], 27307, 536870911, 16, 0⟩) cut16_60075 (Or.inr cut16_27307)
theorem cut14_10923 : feasible 48 14 ⟨[13, 11, 9, 7, 5, 3, 1, 0], 10923, 89489407, 15, 0⟩ = false := closeJoin (fuel := 47) (n := 14) (p := ⟨[13, 11, 9, 7, 5, 3, 1, 0], 10923, 89489407, 15, 0⟩) cut15_27307 (Or.inr cut15_10923)
theorem cut13_2731 : feasible 49 13 ⟨[11, 9, 7, 5, 3, 1, 0], 2731, 5595135, 10, 0⟩ = false := closeJoin (fuel := 48) (n := 13) (p := ⟨[11, 9, 7, 5, 3, 1, 0], 2731, 5595135, 10, 0⟩) cut14_10923 (Or.inl (by decide))
theorem cut12_2731 : feasible 50 12 ⟨[11, 9, 7, 5, 3, 1, 0], 2731, 5595135, 10, 0⟩ = false := closeJoin (fuel := 49) (n := 12) (p := ⟨[11, 9, 7, 5, 3, 1, 0], 2731, 5595135, 10, 0⟩) cut13_6827 (Or.inr cut13_2731)
theorem cut11_683 : feasible 51 11 ⟨[9, 7, 5, 3, 1, 0], 683, 350207, 6, 0⟩ = false := closeJoin (fuel := 50) (n := 11) (p := ⟨[9, 7, 5, 3, 1, 0], 683, 350207, 6, 0⟩) cut12_2731 (Or.inl (by decide))
theorem cut10_683 : feasible 52 10 ⟨[9, 7, 5, 3, 1, 0], 683, 350207, 6, 0⟩ = false := closeJoin (fuel := 51) (n := 10) (p := ⟨[9, 7, 5, 3, 1, 0], 683, 350207, 6, 0⟩) cut11_1707 (Or.inr cut11_683)
theorem cut9_171 : feasible 53 9 ⟨[7, 5, 3, 1, 0], 171, 22015, 3, 0⟩ = false := closeJoin (fuel := 52) (n := 9) (p := ⟨[7, 5, 3, 1, 0], 171, 22015, 3, 0⟩) cut10_683 (Or.inl (by decide))
theorem cut8_171 : feasible 54 8 ⟨[7, 5, 3, 1, 0], 171, 22015, 3, 0⟩ = false := closeJoin (fuel := 53) (n := 8) (p := ⟨[7, 5, 3, 1, 0], 171, 22015, 3, 0⟩) cut9_427 (Or.inr cut9_171)
theorem cut7_43 : feasible 55 7 ⟨[5, 3, 1, 0], 43, 1407, 1, 0⟩ = false := closeJoin (fuel := 54) (n := 7) (p := ⟨[5, 3, 1, 0], 43, 1407, 1, 0⟩) cut8_171 (Or.inl (by decide))
theorem cut6_43 : feasible 56 6 ⟨[5, 3, 1, 0], 43, 1407, 1, 0⟩ = false := closeJoin (fuel := 55) (n := 6) (p := ⟨[5, 3, 1, 0], 43, 1407, 1, 0⟩) cut7_107 (Or.inr cut7_43)
theorem cut5_11 : feasible 57 5 ⟨[3, 1, 0], 11, 95, 0, 0⟩ = false := closeJoin (fuel := 56) (n := 5) (p := ⟨[3, 1, 0], 11, 95, 0, 0⟩) cut6_43 (Or.inl (by decide))
theorem cut4_11 : feasible 58 4 ⟨[3, 1, 0], 11, 95, 0, 0⟩ = false := closeJoin (fuel := 57) (n := 4) (p := ⟨[3, 1, 0], 11, 95, 0, 0⟩) cut5_27 (Or.inr cut5_11)
theorem cut3_3 : feasible 59 3 ⟨[1, 0], 3, 7, 0, 0⟩ = false := closeJoin (fuel := 58) (n := 3) (p := ⟨[1, 0], 3, 7, 0, 0⟩) cut4_11 (Or.inl (by decide))
theorem cut2_3 : feasible 60 2 ⟨[1, 0], 3, 7, 0, 0⟩ = false := closeJoin (fuel := 59) (n := 2) (p := ⟨[1, 0], 3, 7, 0, 0⟩) cut3_7 (Or.inr cut3_3)
theorem cut1_1 : feasible 61 1 ⟨[0], 1, 1, 0, 0⟩ = false := closeJoin (fuel := 60) (n := 1) (p := ⟨[0], 1, 1, 0, 0⟩) cut2_3 (Or.inl (by decide))
theorem cut0_0 : feasible 62 0 ⟨[], 0, 0, 0, 0⟩ = false := closeJoin (fuel := 61) (n := 0) (p := ⟨[], 0, 0, 0, 0⟩) cut1_1 (Or.inl (by decide))

end Erdos28.PrefixCutoff
