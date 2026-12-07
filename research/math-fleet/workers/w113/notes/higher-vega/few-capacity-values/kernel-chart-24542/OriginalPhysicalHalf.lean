import CompactPhysicalRow0
import CompactPhysicalRow1
import CompactPhysicalRow2
import CompactPhysicalRow3
import CompactPhysicalRow4
import CompactPhysicalRow5
import CompactPhysicalRow6
import CompactPhysicalRow7
import CompactPhysicalRow8
import CompactPhysicalRow9
import CompactPhysicalRow10
import CompactPhysicalRow11
import CompactPhysicalRow12
import CompactPhysicalRow13
import CompactPhysicalRow14
import CompactPhysicalRow15
import CompactPhysicalRow16
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem all_physical (r : Ray) (_ : r ∈ L0) (t : Rule) (ht : t ∈ rules) : ValidHalf sites (cap r) (pick r t) := by
  have h : validRow r = true := by
    rcases r with ⟨v,hv⟩
    cases v with
    | zero => exact validity0
    | succ v =>
      cases v with
      | zero => exact validity1
      | succ v =>
        cases v with
        | zero => exact validity2
        | succ v =>
          cases v with
          | zero => exact validity3
          | succ v =>
            cases v with
            | zero => exact validity4
            | succ v =>
              cases v with
              | zero => exact validity5
              | succ v =>
                cases v with
                | zero => exact validity6
                | succ v =>
                  cases v with
                  | zero => exact validity7
                  | succ v =>
                    cases v with
                    | zero => exact validity8
                    | succ v =>
                      cases v with
                      | zero => exact validity9
                      | succ v =>
                        cases v with
                        | zero => exact validity10
                        | succ v =>
                          cases v with
                          | zero => exact validity11
                          | succ v =>
                            cases v with
                            | zero => exact validity12
                            | succ v =>
                              cases v with
                              | zero => exact validity13
                              | succ v =>
                                cases v with
                                | zero => exact validity14
                                | succ v =>
                                  cases v with
                                  | zero => exact validity15
                                  | succ v =>
                                    cases v with
                                    | zero => exact validity16
                                    | succ v =>
                                      omega
  exact of_decide_eq_true ((List.all_eq_true.mp h) t ht)


def Entry (i j : Ray) : Prop :=
  portfolio sites edges rules weight (cap i) (cap j) (pick i) (pick j) = rawGap i j

theorem reflected (i j : Ray) (h : Entry j i) : Entry i j := by
  change portfolio sites edges rules weight (cap i) (cap j) (pick i) (pick j) = rawGap i j
  calc
    _ = portfolio sites edges rules weight (cap j) (cap i) (pick j) (pick i) :=
      portfolio_swap sites edges rules weight (cap i) (cap j) (pick i) (pick j)
    _ = rawGap j i := h
    _ = rawGap i j := table_sym _ j i

theorem row0 (j : Ray) : Entry (0:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair0_0
  | succ v =>
    cases v with
    | zero => exact reflected 0 1 pair1_0
    | succ v =>
      cases v with
      | zero => exact reflected 0 2 pair2_0
      | succ v =>
        cases v with
        | zero => exact reflected 0 3 pair3_0
        | succ v =>
          cases v with
          | zero => exact reflected 0 4 pair4_0
          | succ v =>
            cases v with
            | zero => exact reflected 0 5 pair5_0
            | succ v =>
              cases v with
              | zero => exact reflected 0 6 pair6_0
              | succ v =>
                cases v with
                | zero => exact reflected 0 7 pair7_0
                | succ v =>
                  cases v with
                  | zero => exact reflected 0 8 pair8_0
                  | succ v =>
                    cases v with
                    | zero => exact reflected 0 9 pair9_0
                    | succ v =>
                      cases v with
                      | zero => exact reflected 0 10 pair10_0
                      | succ v =>
                        cases v with
                        | zero => exact reflected 0 11 pair11_0
                        | succ v =>
                          cases v with
                          | zero => exact reflected 0 12 pair12_0
                          | succ v =>
                            cases v with
                            | zero => exact reflected 0 13 pair13_0
                            | succ v =>
                              cases v with
                              | zero => exact reflected 0 14 pair14_0
                              | succ v =>
                                cases v with
                                | zero => exact reflected 0 15 pair15_0
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 0 16 pair16_0
                                  | succ v =>
                                    omega

theorem row1 (j : Ray) : Entry (1:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair1_0
  | succ v =>
    cases v with
    | zero => exact pair1_1
    | succ v =>
      cases v with
      | zero => exact reflected 1 2 pair2_1
      | succ v =>
        cases v with
        | zero => exact reflected 1 3 pair3_1
        | succ v =>
          cases v with
          | zero => exact reflected 1 4 pair4_1
          | succ v =>
            cases v with
            | zero => exact reflected 1 5 pair5_1
            | succ v =>
              cases v with
              | zero => exact reflected 1 6 pair6_1
              | succ v =>
                cases v with
                | zero => exact reflected 1 7 pair7_1
                | succ v =>
                  cases v with
                  | zero => exact reflected 1 8 pair8_1
                  | succ v =>
                    cases v with
                    | zero => exact reflected 1 9 pair9_1
                    | succ v =>
                      cases v with
                      | zero => exact reflected 1 10 pair10_1
                      | succ v =>
                        cases v with
                        | zero => exact reflected 1 11 pair11_1
                        | succ v =>
                          cases v with
                          | zero => exact reflected 1 12 pair12_1
                          | succ v =>
                            cases v with
                            | zero => exact reflected 1 13 pair13_1
                            | succ v =>
                              cases v with
                              | zero => exact reflected 1 14 pair14_1
                              | succ v =>
                                cases v with
                                | zero => exact reflected 1 15 pair15_1
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 1 16 pair16_1
                                  | succ v =>
                                    omega

theorem row2 (j : Ray) : Entry (2:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair2_0
  | succ v =>
    cases v with
    | zero => exact pair2_1
    | succ v =>
      cases v with
      | zero => exact pair2_2
      | succ v =>
        cases v with
        | zero => exact reflected 2 3 pair3_2
        | succ v =>
          cases v with
          | zero => exact reflected 2 4 pair4_2
          | succ v =>
            cases v with
            | zero => exact reflected 2 5 pair5_2
            | succ v =>
              cases v with
              | zero => exact reflected 2 6 pair6_2
              | succ v =>
                cases v with
                | zero => exact reflected 2 7 pair7_2
                | succ v =>
                  cases v with
                  | zero => exact reflected 2 8 pair8_2
                  | succ v =>
                    cases v with
                    | zero => exact reflected 2 9 pair9_2
                    | succ v =>
                      cases v with
                      | zero => exact reflected 2 10 pair10_2
                      | succ v =>
                        cases v with
                        | zero => exact reflected 2 11 pair11_2
                        | succ v =>
                          cases v with
                          | zero => exact reflected 2 12 pair12_2
                          | succ v =>
                            cases v with
                            | zero => exact reflected 2 13 pair13_2
                            | succ v =>
                              cases v with
                              | zero => exact reflected 2 14 pair14_2
                              | succ v =>
                                cases v with
                                | zero => exact reflected 2 15 pair15_2
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 2 16 pair16_2
                                  | succ v =>
                                    omega

theorem row3 (j : Ray) : Entry (3:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair3_0
  | succ v =>
    cases v with
    | zero => exact pair3_1
    | succ v =>
      cases v with
      | zero => exact pair3_2
      | succ v =>
        cases v with
        | zero => exact pair3_3
        | succ v =>
          cases v with
          | zero => exact reflected 3 4 pair4_3
          | succ v =>
            cases v with
            | zero => exact reflected 3 5 pair5_3
            | succ v =>
              cases v with
              | zero => exact reflected 3 6 pair6_3
              | succ v =>
                cases v with
                | zero => exact reflected 3 7 pair7_3
                | succ v =>
                  cases v with
                  | zero => exact reflected 3 8 pair8_3
                  | succ v =>
                    cases v with
                    | zero => exact reflected 3 9 pair9_3
                    | succ v =>
                      cases v with
                      | zero => exact reflected 3 10 pair10_3
                      | succ v =>
                        cases v with
                        | zero => exact reflected 3 11 pair11_3
                        | succ v =>
                          cases v with
                          | zero => exact reflected 3 12 pair12_3
                          | succ v =>
                            cases v with
                            | zero => exact reflected 3 13 pair13_3
                            | succ v =>
                              cases v with
                              | zero => exact reflected 3 14 pair14_3
                              | succ v =>
                                cases v with
                                | zero => exact reflected 3 15 pair15_3
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 3 16 pair16_3
                                  | succ v =>
                                    omega

theorem row4 (j : Ray) : Entry (4:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair4_0
  | succ v =>
    cases v with
    | zero => exact pair4_1
    | succ v =>
      cases v with
      | zero => exact pair4_2
      | succ v =>
        cases v with
        | zero => exact pair4_3
        | succ v =>
          cases v with
          | zero => exact pair4_4
          | succ v =>
            cases v with
            | zero => exact reflected 4 5 pair5_4
            | succ v =>
              cases v with
              | zero => exact reflected 4 6 pair6_4
              | succ v =>
                cases v with
                | zero => exact reflected 4 7 pair7_4
                | succ v =>
                  cases v with
                  | zero => exact reflected 4 8 pair8_4
                  | succ v =>
                    cases v with
                    | zero => exact reflected 4 9 pair9_4
                    | succ v =>
                      cases v with
                      | zero => exact reflected 4 10 pair10_4
                      | succ v =>
                        cases v with
                        | zero => exact reflected 4 11 pair11_4
                        | succ v =>
                          cases v with
                          | zero => exact reflected 4 12 pair12_4
                          | succ v =>
                            cases v with
                            | zero => exact reflected 4 13 pair13_4
                            | succ v =>
                              cases v with
                              | zero => exact reflected 4 14 pair14_4
                              | succ v =>
                                cases v with
                                | zero => exact reflected 4 15 pair15_4
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 4 16 pair16_4
                                  | succ v =>
                                    omega

theorem row5 (j : Ray) : Entry (5:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair5_0
  | succ v =>
    cases v with
    | zero => exact pair5_1
    | succ v =>
      cases v with
      | zero => exact pair5_2
      | succ v =>
        cases v with
        | zero => exact pair5_3
        | succ v =>
          cases v with
          | zero => exact pair5_4
          | succ v =>
            cases v with
            | zero => exact pair5_5
            | succ v =>
              cases v with
              | zero => exact reflected 5 6 pair6_5
              | succ v =>
                cases v with
                | zero => exact reflected 5 7 pair7_5
                | succ v =>
                  cases v with
                  | zero => exact reflected 5 8 pair8_5
                  | succ v =>
                    cases v with
                    | zero => exact reflected 5 9 pair9_5
                    | succ v =>
                      cases v with
                      | zero => exact reflected 5 10 pair10_5
                      | succ v =>
                        cases v with
                        | zero => exact reflected 5 11 pair11_5
                        | succ v =>
                          cases v with
                          | zero => exact reflected 5 12 pair12_5
                          | succ v =>
                            cases v with
                            | zero => exact reflected 5 13 pair13_5
                            | succ v =>
                              cases v with
                              | zero => exact reflected 5 14 pair14_5
                              | succ v =>
                                cases v with
                                | zero => exact reflected 5 15 pair15_5
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 5 16 pair16_5
                                  | succ v =>
                                    omega

theorem row6 (j : Ray) : Entry (6:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair6_0
  | succ v =>
    cases v with
    | zero => exact pair6_1
    | succ v =>
      cases v with
      | zero => exact pair6_2
      | succ v =>
        cases v with
        | zero => exact pair6_3
        | succ v =>
          cases v with
          | zero => exact pair6_4
          | succ v =>
            cases v with
            | zero => exact pair6_5
            | succ v =>
              cases v with
              | zero => exact pair6_6
              | succ v =>
                cases v with
                | zero => exact reflected 6 7 pair7_6
                | succ v =>
                  cases v with
                  | zero => exact reflected 6 8 pair8_6
                  | succ v =>
                    cases v with
                    | zero => exact reflected 6 9 pair9_6
                    | succ v =>
                      cases v with
                      | zero => exact reflected 6 10 pair10_6
                      | succ v =>
                        cases v with
                        | zero => exact reflected 6 11 pair11_6
                        | succ v =>
                          cases v with
                          | zero => exact reflected 6 12 pair12_6
                          | succ v =>
                            cases v with
                            | zero => exact reflected 6 13 pair13_6
                            | succ v =>
                              cases v with
                              | zero => exact reflected 6 14 pair14_6
                              | succ v =>
                                cases v with
                                | zero => exact reflected 6 15 pair15_6
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 6 16 pair16_6
                                  | succ v =>
                                    omega

theorem row7 (j : Ray) : Entry (7:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair7_0
  | succ v =>
    cases v with
    | zero => exact pair7_1
    | succ v =>
      cases v with
      | zero => exact pair7_2
      | succ v =>
        cases v with
        | zero => exact pair7_3
        | succ v =>
          cases v with
          | zero => exact pair7_4
          | succ v =>
            cases v with
            | zero => exact pair7_5
            | succ v =>
              cases v with
              | zero => exact pair7_6
              | succ v =>
                cases v with
                | zero => exact pair7_7
                | succ v =>
                  cases v with
                  | zero => exact reflected 7 8 pair8_7
                  | succ v =>
                    cases v with
                    | zero => exact reflected 7 9 pair9_7
                    | succ v =>
                      cases v with
                      | zero => exact reflected 7 10 pair10_7
                      | succ v =>
                        cases v with
                        | zero => exact reflected 7 11 pair11_7
                        | succ v =>
                          cases v with
                          | zero => exact reflected 7 12 pair12_7
                          | succ v =>
                            cases v with
                            | zero => exact reflected 7 13 pair13_7
                            | succ v =>
                              cases v with
                              | zero => exact reflected 7 14 pair14_7
                              | succ v =>
                                cases v with
                                | zero => exact reflected 7 15 pair15_7
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 7 16 pair16_7
                                  | succ v =>
                                    omega

theorem row8 (j : Ray) : Entry (8:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair8_0
  | succ v =>
    cases v with
    | zero => exact pair8_1
    | succ v =>
      cases v with
      | zero => exact pair8_2
      | succ v =>
        cases v with
        | zero => exact pair8_3
        | succ v =>
          cases v with
          | zero => exact pair8_4
          | succ v =>
            cases v with
            | zero => exact pair8_5
            | succ v =>
              cases v with
              | zero => exact pair8_6
              | succ v =>
                cases v with
                | zero => exact pair8_7
                | succ v =>
                  cases v with
                  | zero => exact pair8_8
                  | succ v =>
                    cases v with
                    | zero => exact reflected 8 9 pair9_8
                    | succ v =>
                      cases v with
                      | zero => exact reflected 8 10 pair10_8
                      | succ v =>
                        cases v with
                        | zero => exact reflected 8 11 pair11_8
                        | succ v =>
                          cases v with
                          | zero => exact reflected 8 12 pair12_8
                          | succ v =>
                            cases v with
                            | zero => exact reflected 8 13 pair13_8
                            | succ v =>
                              cases v with
                              | zero => exact reflected 8 14 pair14_8
                              | succ v =>
                                cases v with
                                | zero => exact reflected 8 15 pair15_8
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 8 16 pair16_8
                                  | succ v =>
                                    omega

theorem row9 (j : Ray) : Entry (9:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair9_0
  | succ v =>
    cases v with
    | zero => exact pair9_1
    | succ v =>
      cases v with
      | zero => exact pair9_2
      | succ v =>
        cases v with
        | zero => exact pair9_3
        | succ v =>
          cases v with
          | zero => exact pair9_4
          | succ v =>
            cases v with
            | zero => exact pair9_5
            | succ v =>
              cases v with
              | zero => exact pair9_6
              | succ v =>
                cases v with
                | zero => exact pair9_7
                | succ v =>
                  cases v with
                  | zero => exact pair9_8
                  | succ v =>
                    cases v with
                    | zero => exact pair9_9
                    | succ v =>
                      cases v with
                      | zero => exact reflected 9 10 pair10_9
                      | succ v =>
                        cases v with
                        | zero => exact reflected 9 11 pair11_9
                        | succ v =>
                          cases v with
                          | zero => exact reflected 9 12 pair12_9
                          | succ v =>
                            cases v with
                            | zero => exact reflected 9 13 pair13_9
                            | succ v =>
                              cases v with
                              | zero => exact reflected 9 14 pair14_9
                              | succ v =>
                                cases v with
                                | zero => exact reflected 9 15 pair15_9
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 9 16 pair16_9
                                  | succ v =>
                                    omega

theorem row10 (j : Ray) : Entry (10:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair10_0
  | succ v =>
    cases v with
    | zero => exact pair10_1
    | succ v =>
      cases v with
      | zero => exact pair10_2
      | succ v =>
        cases v with
        | zero => exact pair10_3
        | succ v =>
          cases v with
          | zero => exact pair10_4
          | succ v =>
            cases v with
            | zero => exact pair10_5
            | succ v =>
              cases v with
              | zero => exact pair10_6
              | succ v =>
                cases v with
                | zero => exact pair10_7
                | succ v =>
                  cases v with
                  | zero => exact pair10_8
                  | succ v =>
                    cases v with
                    | zero => exact pair10_9
                    | succ v =>
                      cases v with
                      | zero => exact pair10_10
                      | succ v =>
                        cases v with
                        | zero => exact reflected 10 11 pair11_10
                        | succ v =>
                          cases v with
                          | zero => exact reflected 10 12 pair12_10
                          | succ v =>
                            cases v with
                            | zero => exact reflected 10 13 pair13_10
                            | succ v =>
                              cases v with
                              | zero => exact reflected 10 14 pair14_10
                              | succ v =>
                                cases v with
                                | zero => exact reflected 10 15 pair15_10
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 10 16 pair16_10
                                  | succ v =>
                                    omega

theorem row11 (j : Ray) : Entry (11:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair11_0
  | succ v =>
    cases v with
    | zero => exact pair11_1
    | succ v =>
      cases v with
      | zero => exact pair11_2
      | succ v =>
        cases v with
        | zero => exact pair11_3
        | succ v =>
          cases v with
          | zero => exact pair11_4
          | succ v =>
            cases v with
            | zero => exact pair11_5
            | succ v =>
              cases v with
              | zero => exact pair11_6
              | succ v =>
                cases v with
                | zero => exact pair11_7
                | succ v =>
                  cases v with
                  | zero => exact pair11_8
                  | succ v =>
                    cases v with
                    | zero => exact pair11_9
                    | succ v =>
                      cases v with
                      | zero => exact pair11_10
                      | succ v =>
                        cases v with
                        | zero => exact pair11_11
                        | succ v =>
                          cases v with
                          | zero => exact reflected 11 12 pair12_11
                          | succ v =>
                            cases v with
                            | zero => exact reflected 11 13 pair13_11
                            | succ v =>
                              cases v with
                              | zero => exact reflected 11 14 pair14_11
                              | succ v =>
                                cases v with
                                | zero => exact reflected 11 15 pair15_11
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 11 16 pair16_11
                                  | succ v =>
                                    omega

theorem row12 (j : Ray) : Entry (12:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair12_0
  | succ v =>
    cases v with
    | zero => exact pair12_1
    | succ v =>
      cases v with
      | zero => exact pair12_2
      | succ v =>
        cases v with
        | zero => exact pair12_3
        | succ v =>
          cases v with
          | zero => exact pair12_4
          | succ v =>
            cases v with
            | zero => exact pair12_5
            | succ v =>
              cases v with
              | zero => exact pair12_6
              | succ v =>
                cases v with
                | zero => exact pair12_7
                | succ v =>
                  cases v with
                  | zero => exact pair12_8
                  | succ v =>
                    cases v with
                    | zero => exact pair12_9
                    | succ v =>
                      cases v with
                      | zero => exact pair12_10
                      | succ v =>
                        cases v with
                        | zero => exact pair12_11
                        | succ v =>
                          cases v with
                          | zero => exact pair12_12
                          | succ v =>
                            cases v with
                            | zero => exact reflected 12 13 pair13_12
                            | succ v =>
                              cases v with
                              | zero => exact reflected 12 14 pair14_12
                              | succ v =>
                                cases v with
                                | zero => exact reflected 12 15 pair15_12
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 12 16 pair16_12
                                  | succ v =>
                                    omega

theorem row13 (j : Ray) : Entry (13:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair13_0
  | succ v =>
    cases v with
    | zero => exact pair13_1
    | succ v =>
      cases v with
      | zero => exact pair13_2
      | succ v =>
        cases v with
        | zero => exact pair13_3
        | succ v =>
          cases v with
          | zero => exact pair13_4
          | succ v =>
            cases v with
            | zero => exact pair13_5
            | succ v =>
              cases v with
              | zero => exact pair13_6
              | succ v =>
                cases v with
                | zero => exact pair13_7
                | succ v =>
                  cases v with
                  | zero => exact pair13_8
                  | succ v =>
                    cases v with
                    | zero => exact pair13_9
                    | succ v =>
                      cases v with
                      | zero => exact pair13_10
                      | succ v =>
                        cases v with
                        | zero => exact pair13_11
                        | succ v =>
                          cases v with
                          | zero => exact pair13_12
                          | succ v =>
                            cases v with
                            | zero => exact pair13_13
                            | succ v =>
                              cases v with
                              | zero => exact reflected 13 14 pair14_13
                              | succ v =>
                                cases v with
                                | zero => exact reflected 13 15 pair15_13
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 13 16 pair16_13
                                  | succ v =>
                                    omega

theorem row14 (j : Ray) : Entry (14:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair14_0
  | succ v =>
    cases v with
    | zero => exact pair14_1
    | succ v =>
      cases v with
      | zero => exact pair14_2
      | succ v =>
        cases v with
        | zero => exact pair14_3
        | succ v =>
          cases v with
          | zero => exact pair14_4
          | succ v =>
            cases v with
            | zero => exact pair14_5
            | succ v =>
              cases v with
              | zero => exact pair14_6
              | succ v =>
                cases v with
                | zero => exact pair14_7
                | succ v =>
                  cases v with
                  | zero => exact pair14_8
                  | succ v =>
                    cases v with
                    | zero => exact pair14_9
                    | succ v =>
                      cases v with
                      | zero => exact pair14_10
                      | succ v =>
                        cases v with
                        | zero => exact pair14_11
                        | succ v =>
                          cases v with
                          | zero => exact pair14_12
                          | succ v =>
                            cases v with
                            | zero => exact pair14_13
                            | succ v =>
                              cases v with
                              | zero => exact pair14_14
                              | succ v =>
                                cases v with
                                | zero => exact reflected 14 15 pair15_14
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 14 16 pair16_14
                                  | succ v =>
                                    omega

theorem row15 (j : Ray) : Entry (15:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair15_0
  | succ v =>
    cases v with
    | zero => exact pair15_1
    | succ v =>
      cases v with
      | zero => exact pair15_2
      | succ v =>
        cases v with
        | zero => exact pair15_3
        | succ v =>
          cases v with
          | zero => exact pair15_4
          | succ v =>
            cases v with
            | zero => exact pair15_5
            | succ v =>
              cases v with
              | zero => exact pair15_6
              | succ v =>
                cases v with
                | zero => exact pair15_7
                | succ v =>
                  cases v with
                  | zero => exact pair15_8
                  | succ v =>
                    cases v with
                    | zero => exact pair15_9
                    | succ v =>
                      cases v with
                      | zero => exact pair15_10
                      | succ v =>
                        cases v with
                        | zero => exact pair15_11
                        | succ v =>
                          cases v with
                          | zero => exact pair15_12
                          | succ v =>
                            cases v with
                            | zero => exact pair15_13
                            | succ v =>
                              cases v with
                              | zero => exact pair15_14
                              | succ v =>
                                cases v with
                                | zero => exact pair15_15
                                | succ v =>
                                  cases v with
                                  | zero => exact reflected 15 16 pair16_15
                                  | succ v =>
                                    omega

theorem row16 (j : Ray) : Entry (16:Ray) j := by
  rcases j with ⟨v,hv⟩
  cases v with
  | zero => exact pair16_0
  | succ v =>
    cases v with
    | zero => exact pair16_1
    | succ v =>
      cases v with
      | zero => exact pair16_2
      | succ v =>
        cases v with
        | zero => exact pair16_3
        | succ v =>
          cases v with
          | zero => exact pair16_4
          | succ v =>
            cases v with
            | zero => exact pair16_5
            | succ v =>
              cases v with
              | zero => exact pair16_6
              | succ v =>
                cases v with
                | zero => exact pair16_7
                | succ v =>
                  cases v with
                  | zero => exact pair16_8
                  | succ v =>
                    cases v with
                    | zero => exact pair16_9
                    | succ v =>
                      cases v with
                      | zero => exact pair16_10
                      | succ v =>
                        cases v with
                        | zero => exact pair16_11
                        | succ v =>
                          cases v with
                          | zero => exact pair16_12
                          | succ v =>
                            cases v with
                            | zero => exact pair16_13
                            | succ v =>
                              cases v with
                              | zero => exact pair16_14
                              | succ v =>
                                cases v with
                                | zero => exact pair16_15
                                | succ v =>
                                  cases v with
                                  | zero => exact pair16_16
                                  | succ v =>
                                    omega

theorem original_entries (i j : Ray) :
    portfolio sites edges rules weight (cap i) (cap j) (pick i) (pick j) = rawGap i j := by
  rcases i with ⟨v,hv⟩
  cases v with
  | zero => exact row0 j
  | succ v =>
    cases v with
    | zero => exact row1 j
    | succ v =>
      cases v with
      | zero => exact row2 j
      | succ v =>
        cases v with
        | zero => exact row3 j
        | succ v =>
          cases v with
          | zero => exact row4 j
          | succ v =>
            cases v with
            | zero => exact row5 j
            | succ v =>
              cases v with
              | zero => exact row6 j
              | succ v =>
                cases v with
                | zero => exact row7 j
                | succ v =>
                  cases v with
                  | zero => exact row8 j
                  | succ v =>
                    cases v with
                    | zero => exact row9 j
                    | succ v =>
                      cases v with
                      | zero => exact row10 j
                      | succ v =>
                        cases v with
                        | zero => exact row11 j
                        | succ v =>
                          cases v with
                          | zero => exact row12 j
                          | succ v =>
                            cases v with
                            | zero => exact row13 j
                            | succ v =>
                              cases v with
                              | zero => exact row14 j
                              | succ v =>
                                cases v with
                                | zero => exact row15 j
                                | succ v =>
                                  cases v with
                                  | zero => exact row16 j
                                  | succ v =>
                                    omega
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem original_physical_sparse_half (a : Ray → R) (ha : ∀ i, i ∈ L0 → 0 ≤ a i) :
    ∃ t, t ∈ rules ∧
      ValidHalf sites (combine L0 a (fun r i => (cap r i:R))) (combine L0 a (fun r i => (pick r t i:R))) ∧
      25 * polar edges (combine L0 a (fun r i => (pick r t i:R))) (combine L0 a (fun r i => (pick r t i:R))) ≤
      4 * total sites (combine L0 a (fun r i => (cap r i:R))) * total sites (combine L0 a (fun r i => (cap r i:R))) := by
  apply finite_ray_sparse_half sites edges rules (fun t => (weight t:R)) L0 a
      (fun r i => (cap r i:R)) (fun r t i => (pick r t i:R)) ha (by decide)
  · intro t ht
    simpa only [Ring.intCast_zero] using (cast_lt (R:=R) (weight_positive t ht))
  · intro r hr t ht
    exact valid_lift sites _ _ (all_physical r hr t ht)
  · have same : (fun i j => portfolio sites edges rules (fun t => (weight t:R))
          (fun k => (cap i k:R)) (fun k => (cap j k:R))
          (fun t k => (pick i t k:R)) (fun t k => (pick j t k:R))) = castMatrix (R:=R) rawGap := by
      funext i j
      change _ = ((rawGap i j : Int) : R)
      rw [portfolio_cast, original_entries i j]
    rw [same]
    exact physical_gap_nonnegative a ha

#print axioms original_physical_sparse_half
end W113.OriginalPhysicalHalf
