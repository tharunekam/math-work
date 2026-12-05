module

prelude
public import FastPower
public import Init.Data.List.Lemmas

public section
namespace A154258.Block.Lucas.Fast
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem checks12487 :
    check 12487 3 (12487-1) true = true ∧
    ([2, 3, 2081] : List Nat).all (fun q => check 12487 3 ((12487-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks12553 :
    check 12553 5 (12553-1) true = true ∧
    ([2, 2, 2, 3, 523] : List Nat).all (fun q => check 12553 5 ((12553-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks12781 :
    check 12781 2 (12781-1) true = true ∧
    ([2, 2, 3, 3, 5, 71] : List Nat).all (fun q => check 12781 2 ((12781-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks13339 :
    check 13339 2 (13339-1) true = true ∧
    ([2, 3, 3, 3, 13, 19] : List Nat).all (fun q => check 13339 2 ((13339-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks13873 :
    check 13873 5 (13873-1) true = true ∧
    ([2, 2, 2, 2, 3, 17, 17] : List Nat).all (fun q => check 13873 5 ((13873-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks14009 :
    check 14009 3 (14009-1) true = true ∧
    ([2, 2, 2, 17, 103] : List Nat).all (fun q => check 14009 3 ((14009-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks14051 :
    check 14051 2 (14051-1) true = true ∧
    ([2, 5, 5, 281] : List Nat).all (fun q => check 14051 2 ((14051-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks15233 :
    check 15233 3 (15233-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 2, 7, 17] : List Nat).all (fun q => check 15233 3 ((15233-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks16427 :
    check 16427 2 (16427-1) true = true ∧
    ([2, 43, 191] : List Nat).all (fun q => check 16427 2 ((16427-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks16921 :
    check 16921 17 (16921-1) true = true ∧
    ([2, 2, 2, 3, 3, 5, 47] : List Nat).all (fun q => check 16921 17 ((16921-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17027 :
    check 17027 2 (17027-1) true = true ∧
    ([2, 8513] : List Nat).all (fun q => check 17027 2 ((17027-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17747 :
    check 17747 2 (17747-1) true = true ∧
    ([2, 19, 467] : List Nat).all (fun q => check 17747 2 ((17747-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17749 :
    check 17749 2 (17749-1) true = true ∧
    ([2, 2, 3, 3, 17, 29] : List Nat).all (fun q => check 17749 2 ((17749-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17839 :
    check 17839 6 (17839-1) true = true ∧
    ([2, 3, 3, 991] : List Nat).all (fun q => check 17839 6 ((17839-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks18311 :
    check 18311 13 (18311-1) true = true ∧
    ([2, 5, 1831] : List Nat).all (fun q => check 18311 13 ((18311-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks19709 :
    check 19709 2 (19709-1) true = true ∧
    ([2, 2, 13, 379] : List Nat).all (fun q => check 19709 2 ((19709-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks20509 :
    check 20509 2 (20509-1) true = true ∧
    ([2, 2, 3, 1709] : List Nat).all (fun q => check 20509 2 ((20509-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks25117 :
    check 25117 5 (25117-1) true = true ∧
    ([2, 2, 3, 7, 13, 23] : List Nat).all (fun q => check 25117 5 ((25117-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks25169 :
    check 25169 3 (25169-1) true = true ∧
    ([2, 2, 2, 2, 11, 11, 13] : List Nat).all (fun q => check 25169 3 ((25169-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks30071 :
    check 30071 13 (30071-1) true = true ∧
    ([2, 5, 31, 97] : List Nat).all (fun q => check 30071 13 ((30071-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks30467 :
    check 30467 2 (30467-1) true = true ∧
    ([2, 15233] : List Nat).all (fun q => check 30467 2 ((30467-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks31159 :
    check 31159 3 (31159-1) true = true ∧
    ([2, 3, 3, 3, 577] : List Nat).all (fun q => check 31159 3 ((31159-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks32191 :
    check 32191 6 (32191-1) true = true ∧
    ([2, 3, 5, 29, 37] : List Nat).all (fun q => check 32191 6 ((32191-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks32633 :
    check 32633 3 (32633-1) true = true ∧
    ([2, 2, 2, 4079] : List Nat).all (fun q => check 32633 3 ((32633-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks34721 :
    check 34721 3 (34721-1) true = true ∧
    ([2, 2, 2, 2, 2, 5, 7, 31] : List Nat).all (fun q => check 34721 3 ((34721-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks38651 :
    check 38651 2 (38651-1) true = true ∧
    ([2, 5, 5, 773] : List Nat).all (fun q => check 38651 2 ((38651-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks43093 :
    check 43093 5 (43093-1) true = true ∧
    ([2, 2, 3, 3, 3, 3, 7, 19] : List Nat).all (fun q => check 43093 5 ((43093-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks43189 :
    check 43189 2 (43189-1) true = true ∧
    ([2, 2, 3, 59, 61] : List Nat).all (fun q => check 43189 2 ((43189-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks46957 :
    check 46957 5 (46957-1) true = true ∧
    ([2, 2, 3, 7, 13, 43] : List Nat).all (fun q => check 46957 5 ((46957-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks47317 :
    check 47317 6 (47317-1) true = true ∧
    ([2, 2, 3, 3943] : List Nat).all (fun q => check 47317 6 ((47317-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks47623 :
    check 47623 3 (47623-1) true = true ∧
    ([2, 3, 7937] : List Nat).all (fun q => check 47623 3 ((47623-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks48731 :
    check 48731 6 (48731-1) true = true ∧
    ([2, 5, 11, 443] : List Nat).all (fun q => check 48731 6 ((48731-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks48857 :
    check 48857 3 (48857-1) true = true ∧
    ([2, 2, 2, 31, 197] : List Nat).all (fun q => check 48857 3 ((48857-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks50753 :
    check 50753 3 (50753-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 13, 61] : List Nat).all (fun q => check 50753 3 ((50753-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks51427 :
    check 51427 2 (51427-1) true = true ∧
    ([2, 3, 3, 2857] : List Nat).all (fun q => check 51427 2 ((51427-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks66973 :
    check 66973 2 (66973-1) true = true ∧
    ([2, 2, 3, 5581] : List Nat).all (fun q => check 66973 2 ((66973-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks72101 :
    check 72101 2 (72101-1) true = true ∧
    ([2, 2, 5, 5, 7, 103] : List Nat).all (fun q => check 72101 2 ((72101-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks74923 :
    check 74923 5 (74923-1) true = true ∧
    ([2, 3, 12487] : List Nat).all (fun q => check 74923 5 ((74923-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks99131 :
    check 99131 6 (99131-1) true = true ∧
    ([2, 5, 23, 431] : List Nat).all (fun q => check 99131 6 ((99131-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks100829 :
    check 100829 2 (100829-1) true = true ∧
    ([2, 2, 7, 13, 277] : List Nat).all (fun q => check 100829 2 ((100829-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks104639 :
    check 104639 13 (104639-1) true = true ∧
    ([2, 113, 463] : List Nat).all (fun q => check 104639 13 ((104639-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks128551 :
    check 128551 11 (128551-1) true = true ∧
    ([2, 3, 5, 5, 857] : List Nat).all (fun q => check 128551 11 ((128551-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks132701 :
    check 132701 2 (132701-1) true = true ∧
    ([2, 2, 5, 5, 1327] : List Nat).all (fun q => check 132701 2 ((132701-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks134257 :
    check 134257 5 (134257-1) true = true ∧
    ([2, 2, 2, 2, 3, 2797] : List Nat).all (fun q => check 134257 5 ((134257-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks140263 :
    check 140263 3 (140263-1) true = true ∧
    ([2, 3, 97, 241] : List Nat).all (fun q => check 140263 3 ((140263-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks176777 :
    check 176777 3 (176777-1) true = true ∧
    ([2, 2, 2, 19, 1163] : List Nat).all (fun q => check 176777 3 ((176777-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks182821 :
    check 182821 6 (182821-1) true = true ∧
    ([2, 2, 3, 5, 11, 277] : List Nat).all (fun q => check 182821 6 ((182821-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks192949 :
    check 192949 2 (192949-1) true = true ∧
    ([2, 2, 3, 7, 2297] : List Nat).all (fun q => check 192949 2 ((192949-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks240139 :
    check 240139 2 (240139-1) true = true ∧
    ([2, 3, 3, 3, 4447] : List Nat).all (fun q => check 240139 2 ((240139-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks261323 :
    check 261323 2 (261323-1) true = true ∧
    ([2, 193, 677] : List Nat).all (fun q => check 261323 2 ((261323-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks265403 :
    check 265403 2 (265403-1) true = true ∧
    ([2, 132701] : List Nat).all (fun q => check 265403 2 ((265403-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks321911 :
    check 321911 13 (321911-1) true = true ∧
    ([2, 5, 32191] : List Nat).all (fun q => check 321911 13 ((321911-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks360853 :
    check 360853 2 (360853-1) true = true ∧
    ([2, 2, 3, 30071] : List Nat).all (fun q => check 360853 2 ((360853-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks386501 :
    check 386501 3 (386501-1) true = true ∧
    ([2, 2, 5, 5, 5, 773] : List Nat).all (fun q => check 386501 3 ((386501-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks479569 :
    check 479569 7 (479569-1) true = true ∧
    ([2, 2, 2, 2, 3, 97, 103] : List Nat).all (fun q => check 479569 7 ((479569-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks514271 :
    check 514271 7 (514271-1) true = true ∧
    ([2, 5, 51427] : List Nat).all (fun q => check 514271 7 ((514271-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks530807 :
    check 530807 5 (530807-1) true = true ∧
    ([2, 265403] : List Nat).all (fun q => check 530807 5 ((530807-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks568133 :
    check 568133 2 (568133-1) true = true ∧
    ([2, 2, 173, 821] : List Nat).all (fun q => check 568133 2 ((568133-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks702869 :
    check 702869 2 (702869-1) true = true ∧
    ([2, 2, 199, 883] : List Nat).all (fun q => check 702869 2 ((702869-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks712681 :
    check 712681 13 (712681-1) true = true ∧
    ([2, 2, 2, 3, 5, 5939] : List Nat).all (fun q => check 712681 13 ((712681-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks816271 :
    check 816271 6 (816271-1) true = true ∧
    ([2, 3, 5, 7, 13, 13, 23] : List Nat).all (fun q => check 816271 6 ((816271-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks851351 :
    check 851351 7 (851351-1) true = true ∧
    ([2, 5, 5, 17027] : List Nat).all (fun q => check 851351 7 ((851351-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks868867 :
    check 868867 5 (868867-1) true = true ∧
    ([2, 3, 179, 809] : List Nat).all (fun q => check 868867 5 ((868867-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks958339 :
    check 958339 2 (958339-1) true = true ∧
    ([2, 3, 3, 3, 17747] : List Nat).all (fun q => check 958339 2 ((958339-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1029521 :
    check 1029521 3 (1029521-1) true = true ∧
    ([2, 2, 2, 2, 5, 17, 757] : List Nat).all (fun q => check 1029521 3 ((1029521-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1085407 :
    check 1085407 3 (1085407-1) true = true ∧
    ([2, 3, 7, 43, 601] : List Nat).all (fun q => check 1085407 3 ((1085407-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1208387 :
    check 1208387 2 (1208387-1) true = true ∧
    ([2, 43, 14051] : List Nat).all (fun q => check 1208387 2 ((1208387-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1273543 :
    check 1273543 3 (1273543-1) true = true ∧
    ([2, 3, 31, 41, 167] : List Nat).all (fun q => check 1273543 3 ((1273543-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1301347 :
    check 1301347 11 (1301347-1) true = true ∧
    ([2, 3, 3, 3, 3, 29, 277] : List Nat).all (fun q => check 1301347 11 ((1301347-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1610347 :
    check 1610347 2 (1610347-1) true = true ∧
    ([2, 3, 59, 4549] : List Nat).all (fun q => check 1610347 2 ((1610347-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1736051 :
    check 1736051 2 (1736051-1) true = true ∧
    ([2, 5, 5, 34721] : List Nat).all (fun q => check 1736051 2 ((1736051-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1812091 :
    check 1812091 3 (1812091-1) true = true ∧
    ([2, 3, 5, 7, 8629] : List Nat).all (fun q => check 1812091 3 ((1812091-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2715997 :
    check 2715997 5 (2715997-1) true = true ∧
    ([2, 2, 3, 239, 947] : List Nat).all (fun q => check 2715997 5 ((2715997-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2720897 :
    check 2720897 3 (2720897-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 2, 29, 733] : List Nat).all (fun q => check 2720897 3 ((2720897-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2901097 :
    check 2901097 10 (2901097-1) true = true ∧
    ([2, 2, 2, 3, 3, 3, 3, 11, 11, 37] : List Nat).all (fun q => check 2901097 10 ((2901097-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks3135877 :
    check 3135877 5 (3135877-1) true = true ∧
    ([2, 2, 3, 261323] : List Nat).all (fun q => check 3135877 5 ((3135877-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks3137593 :
    check 3137593 5 (3137593-1) true = true ∧
    ([2, 2, 2, 3, 239, 547] : List Nat).all (fun q => check 3137593 5 ((3137593-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks3515713 :
    check 3515713 5 (3515713-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 3, 18311] : List Nat).all (fun q => check 3515713 5 ((3515713-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks4022063 :
    check 4022063 5 (4022063-1) true = true ∧
    ([2, 11, 182821] : List Nat).all (fun q => check 4022063 5 ((4022063-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks4669277 :
    check 4669277 2 (4669277-1) true = true ∧
    ([2, 2, 23, 50753] : List Nat).all (fun q => check 4669277 2 ((4669277-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks7250323 :
    check 7250323 2 (7250323-1) true = true ∧
    ([2, 3, 1208387] : List Nat).all (fun q => check 7250323 2 ((7250323-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks7496519 :
    check 7496519 7 (7496519-1) true = true ∧
    ([2, 281, 13339] : List Nat).all (fun q => check 7496519 7 ((7496519-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks11418857 :
    check 11418857 3 (11418857-1) true = true ∧
    ([2, 2, 2, 23, 229, 271] : List Nat).all (fun q => check 11418857 3 ((11418857-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks16366183 :
    check 16366183 3 (16366183-1) true = true ∧
    ([2, 3, 7, 19, 20509] : List Nat).all (fun q => check 16366183 3 ((16366183-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks18126533 :
    check 18126533 2 (18126533-1) true = true ∧
    ([2, 2, 19, 19, 12553] : List Nat).all (fun q => check 18126533 2 ((18126533-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks21881029 :
    check 21881029 2 (21881029-1) true = true ∧
    ([2, 2, 3, 13, 140263] : List Nat).all (fun q => check 21881029 2 ((21881029-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks27081709 :
    check 27081709 10 (27081709-1) true = true ∧
    ([2, 2, 3, 29, 59, 1319] : List Nat).all (fun q => check 27081709 10 ((27081709-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks27159959 :
    check 27159959 7 (27159959-1) true = true ∧
    ([2, 7, 41, 47317] : List Nat).all (fun q => check 27159959 7 ((27159959-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks31436219 :
    check 31436219 2 (31436219-1) true = true ∧
    ([2, 11, 103, 13873] : List Nat).all (fun q => check 31436219 2 ((31436219-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks37515437 :
    check 37515437 2 (37515437-1) true = true ∧
    ([2, 2, 7, 43, 31159] : List Nat).all (fun q => check 37515437 2 ((37515437-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks40910801 :
    check 40910801 3 (40910801-1) true = true ∧
    ([2, 2, 2, 2, 5, 5, 7, 19, 769] : List Nat).all (fun q => check 40910801 3 ((40910801-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks54319919 :
    check 54319919 11 (54319919-1) true = true ∧
    ([2, 27159959] : List Nat).all (fun q => check 54319919 11 ((54319919-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks65301529 :
    check 65301529 7 (65301529-1) true = true ∧
    ([2, 2, 2, 3, 2720897] : List Nat).all (fun q => check 65301529 7 ((65301529-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks82178851 :
    check 82178851 2 (82178851-1) true = true ∧
    ([2, 3, 5, 5, 13, 17, 37, 67] : List Nat).all (fun q => check 82178851 2 ((82178851-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks122386373 :
    check 122386373 2 (122386373-1) true = true ∧
    ([2, 2, 19, 1610347] : List Nat).all (fun q => check 122386373 2 ((122386373-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks122920729 :
    check 122920729 33 (122920729-1) true = true ∧
    ([2, 2, 2, 3, 7, 19, 97, 397] : List Nat).all (fun q => check 122920729 33 ((122920729-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks132650233 :
    check 132650233 15 (132650233-1) true = true ∧
    ([2, 2, 2, 3, 11, 13, 38651] : List Nat).all (fun q => check 132650233 15 ((132650233-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks136761283 :
    check 136761283 2 (136761283-1) true = true ∧
    ([2, 3, 3, 7, 1085407] : List Nat).all (fun q => check 136761283 2 ((136761283-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks300123497 :
    check 300123497 3 (300123497-1) true = true ∧
    ([2, 2, 2, 37515437] : List Nat).all (fun q => check 300123497 3 ((300123497-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks307928087 :
    check 307928087 5 (307928087-1) true = true ∧
    ([2, 271, 568133] : List Nat).all (fun q => check 307928087 5 ((307928087-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks409708037 :
    check 409708037 2 (409708037-1) true = true ∧
    ([2, 2, 59, 1736051] : List Nat).all (fun q => check 409708037 2 ((409708037-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks421425689 :
    check 421425689 3 (421425689-1) true = true ∧
    ([2, 2, 2, 23, 47, 48731] : List Nat).all (fun q => check 421425689 3 ((421425689-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks490985491 :
    check 490985491 2 (490985491-1) true = true ∧
    ([2, 3, 5, 16366183] : List Nat).all (fun q => check 490985491 2 ((490985491-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks888944113 :
    check 888944113 5 (888944113-1) true = true ∧
    ([2, 2, 2, 2, 3, 3, 3, 7, 23, 12781] : List Nat).all (fun q => check 888944113 5 ((888944113-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1439122891 :
    check 1439122891 10 (1439122891-1) true = true ∧
    ([2, 3, 5, 19, 19, 83, 1601] : List Nat).all (fun q => check 1439122891 10 ((1439122891-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1769602453 :
    check 1769602453 2 (1769602453-1) true = true ∧
    ([2, 2, 3, 47, 3137593] : List Nat).all (fun q => check 1769602453 2 ((1769602453-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2700817927 :
    check 2700817927 3 (2700817927-1) true = true ∧
    ([2, 3, 181, 613, 4057] : List Nat).all (fun q => check 2700817927 3 ((2700817927-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2880973649 :
    check 2880973649 3 (2880973649-1) true = true ∧
    ([2, 2, 2, 2, 7, 19, 571, 2371] : List Nat).all (fun q => check 2880973649 3 ((2880973649-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks11123707321 :
    check 11123707321 7 (11123707321-1) true = true ∧
    ([2, 2, 2, 3, 3, 3, 3, 5, 11, 19, 16427] : List Nat).all (fun q => check 11123707321 7 ((11123707321-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks13148616161 :
    check 13148616161 3 (13148616161-1) true = true ∧
    ([2, 2, 2, 2, 2, 5, 82178851] : List Nat).all (fun q => check 13148616161 3 ((13148616161-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17981517269 :
    check 17981517269 2 (17981517269-1) true = true ∧
    ([2, 2, 11, 13, 31436219] : List Nat).all (fun q => check 17981517269 2 ((17981517269-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks40767429337 :
    check 40767429337 5 (40767429337-1) true = true ∧
    ([2, 2, 2, 3, 43, 5119, 7717] : List Nat).all (fun q => check 40767429337 5 ((40767429337-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks47389660613 :
    check 47389660613 2 (47389660613-1) true = true ∧
    ([2, 2, 7, 29, 151, 386501] : List Nat).all (fun q => check 47389660613 2 ((47389660613-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks53398649081 :
    check 53398649081 6 (53398649081-1) true = true ∧
    ([2, 2, 2, 5, 7, 199, 958339] : List Nat).all (fun q => check 53398649081 6 ((53398649081-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks61362672067 :
    check 61362672067 2 (61362672067-1) true = true ∧
    ([2, 3, 3, 3, 83, 317, 43189] : List Nat).all (fun q => check 61362672067 2 ((61362672067-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks82787922589 :
    check 82787922589 2 (82787922589-1) true = true ∧
    ([2, 2, 3, 7, 31, 151, 311, 677] : List Nat).all (fun q => check 82787922589 2 ((82787922589-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks94779321227 :
    check 94779321227 2 (94779321227-1) true = true ∧
    ([2, 47389660613] : List Nat).all (fun q => check 94779321227 2 ((94779321227-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks101305761269 :
    check 101305761269 2 (101305761269-1) true = true ∧
    ([2, 2, 19, 23, 71, 816271] : List Nat).all (fun q => check 101305761269 2 ((101305761269-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks106797298163 :
    check 106797298163 2 (106797298163-1) true = true ∧
    ([2, 53398649081] : List Nat).all (fun q => check 106797298163 2 ((106797298163-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks136951432729 :
    check 136951432729 13 (136951432729-1) true = true ∧
    ([2, 2, 2, 3, 11, 191, 2715997] : List Nat).all (fun q => check 136951432729 13 ((136951432729-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks186141479989 :
    check 186141479989 2 (186141479989-1) true = true ∧
    ([2, 2, 3, 53, 2797, 104639] : List Nat).all (fun q => check 186141479989 2 ((186141479989-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks205379410097 :
    check 205379410097 5 (205379410097-1) true = true ∧
    ([2, 2, 2, 2, 7, 29, 877, 72101] : List Nat).all (fun q => check 205379410097 5 ((205379410097-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks547805730917 :
    check 547805730917 2 (547805730917-1) true = true ∧
    ([2, 2, 136951432729] : List Nat).all (fun q => check 547805730917 2 ((547805730917-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks585710702347 :
    check 585710702347 3 (585710702347-1) true = true ∧
    ([2, 3, 7, 11, 16921, 74923] : List Nat).all (fun q => check 585710702347 3 ((585710702347-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks827879225891 :
    check 827879225891 2 (827879225891-1) true = true ∧
    ([2, 5, 82787922589] : List Nat).all (fun q => check 827879225891 2 ((827879225891-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks880761632363 :
    check 880761632363 2 (880761632363-1) true = true ∧
    ([2, 17, 134257, 192949] : List Nat).all (fun q => check 880761632363 2 ((880761632363-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1419221167307 :
    check 1419221167307 2 (1419221167307-1) true = true ∧
    ([2, 401, 1769602453] : List Nat).all (fun q => check 1419221167307 2 ((1419221167307-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1761523264727 :
    check 1761523264727 5 (1761523264727-1) true = true ∧
    ([2, 880761632363] : List Nat).all (fun q => check 1761523264727 5 ((1761523264727-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2593435927217 :
    check 2593435927217 3 (2593435927217-1) true = true ∧
    ([2, 2, 2, 2, 23, 8111, 868867] : List Nat).all (fun q => check 2593435927217 3 ((2593435927217-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2776729752239 :
    check 2776729752239 7 (2776729752239-1) true = true ∧
    ([2, 13, 106797298163] : List Nat).all (fun q => check 2776729752239 7 ((2776729752239-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks4367526643091 :
    check 4367526643091 2 (4367526643091-1) true = true ∧
    ([2, 5, 13, 32633, 1029521] : List Nat).all (fun q => check 4367526643091 2 ((4367526643091-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks5166072647191 :
    check 5166072647191 3 (5166072647191-1) true = true ∧
    ([2, 3, 3, 3, 5, 7, 13, 29, 7250323] : List Nat).all (fun q => check 5166072647191 3 ((5166072647191-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks10037836235359 :
    check 10037836235359 3 (10037836235359-1) true = true ∧
    ([2, 3, 3, 19, 67, 151, 2901097] : List Nat).all (fun q => check 10037836235359 3 ((10037836235359-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks10945587820081 :
    check 10945587820081 11 (10945587820081-1) true = true ∧
    ([2, 2, 2, 2, 3, 5, 37, 233, 911, 5807] : List Nat).all (fun q => check 10945587820081 11 ((10945587820081-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks13150673934943 :
    check 13150673934943 3 (13150673934943-1) true = true ∧
    ([2, 3, 19, 23, 29, 43, 4022063] : List Nat).all (fun q => check 13150673934943 3 ((13150673934943-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks15453301603559 :
    check 15453301603559 7 (15453301603559-1) true = true ∧
    ([2, 7, 13, 59, 1439122891] : List Nat).all (fun q => check 15453301603559 7 ((15453301603559-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks17549724211163 :
    check 17549724211163 2 (17549724211163-1) true = true ∧
    ([2, 11, 13, 61362672067] : List Nat).all (fun q => check 17549724211163 2 ((17549724211163-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks25000236054967 :
    check 25000236054967 3 (25000236054967-1) true = true ∧
    ([2, 3, 30467, 136761283] : List Nat).all (fun q => check 25000236054967 3 ((25000236054967-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks30906603207119 :
    check 30906603207119 17 (30906603207119-1) true = true ∧
    ([2, 15453301603559] : List Nat).all (fun q => check 30906603207119 17 ((30906603207119-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks34061308015369 :
    check 34061308015369 7 (34061308015369-1) true = true ∧
    ([2, 2, 2, 3, 1419221167307] : List Nat).all (fun q => check 34061308015369 7 ((34061308015369-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks35099448422327 :
    check 35099448422327 5 (35099448422327-1) true = true ∧
    ([2, 17549724211163] : List Nat).all (fun q => check 35099448422327 5 ((35099448422327-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks40151344941437 :
    check 40151344941437 2 (40151344941437-1) true = true ∧
    ([2, 2, 10037836235359] : List Nat).all (fun q => check 40151344941437 2 ((40151344941437-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks80238608334223 :
    check 80238608334223 3 (80238608334223-1) true = true ∧
    ([2, 3, 13, 2441, 421425689] : List Nat).all (fun q => check 80238608334223 3 ((80238608334223-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks151260523266829 :
    check 151260523266829 2 (151260523266829-1) true = true ∧
    ([2, 2, 3, 701, 17981517269] : List Nat).all (fun q => check 151260523266829 2 ((151260523266829-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks179986462138877 :
    check 179986462138877 2 (179986462138877-1) true = true ∧
    ([2, 2, 313, 479, 300123497] : List Nat).all (fun q => check 179986462138877 2 ((179986462138877-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks401812451164373 :
    check 401812451164373 2 (401812451164373-1) true = true ∧
    ([2, 2, 23, 4367526643091] : List Nat).all (fun q => check 401812451164373 2 ((401812451164373-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks642731573704721 :
    check 642731573704721 3 (642731573704721-1) true = true ∧
    ([2, 2, 2, 2, 5, 23, 31, 811, 2689, 5167] : List Nat).all (fun q => check 642731573704721 3 ((642731573704721-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks865750944461089 :
    check 865750944461089 26 (865750944461089-1) true = true ∧
    ([2, 2, 2, 2, 2, 3, 7, 37, 48857, 712681] : List Nat).all (fun q => check 865750944461089 26 ((865750944461089-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks975883888658759 :
    check 975883888658759 11 (975883888658759-1) true = true ∧
    ([2, 277, 1761523264727] : List Nat).all (fun q => check 975883888658759 11 ((975883888658759-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1325686420607663 :
    check 1325686420607663 5 (1325686420607663-1) true = true ∧
    ([2, 37, 557, 17749, 1812091] : List Nat).all (fun q => check 1325686420607663 5 ((1325686420607663-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1397488882640107 :
    check 1397488882640107 2 (1397488882640107-1) true = true ∧
    ([2, 3, 1237, 25117, 7496519] : List Nat).all (fun q => check 1397488882640107 2 ((1397488882640107-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1815846139625101 :
    check 1815846139625101 2 (1815846139625101-1) true = true ∧
    ([2, 2, 3, 5, 5, 11, 619, 888944113] : List Nat).all (fun q => check 1815846139625101 2 ((1815846139625101-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2325203384640397 :
    check 2325203384640397 6 (2325203384640397-1) true = true ∧
    ([2, 2, 3, 13, 41, 1097, 3343, 99131] : List Nat).all (fun q => check 2325203384640397 6 ((2325203384640397-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2918326123267543 :
    check 2918326123267543 3 (2918326123267543-1) true = true ∧
    ([2, 3, 3, 13, 67, 186141479989] : List Nat).all (fun q => check 2918326123267543 3 ((2918326123267543-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks4007134239501401 :
    check 4007134239501401 3 (4007134239501401-1) true = true ∧
    ([2, 2, 2, 5, 5, 7, 17, 6217, 27081709] : List Nat).all (fun q => check 4007134239501401 3 ((4007134239501401-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks6321028856880811 :
    check 6321028856880811 2 (6321028856880811-1) true = true ∧
    ([2, 3, 5, 514271, 409708037] : List Nat).all (fun q => check 6321028856880811 2 ((6321028856880811-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks11673304493070173 :
    check 11673304493070173 2 (11673304493070173-1) true = true ∧
    ([2, 2, 2918326123267543] : List Nat).all (fun q => check 11673304493070173 2 ((11673304493070173-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks21216515958415411 :
    check 21216515958415411 3 (21216515958415411-1) true = true ∧
    ([2, 3, 5, 1291, 547805730917] : List Nat).all (fun q => check 21216515958415411 3 ((21216515958415411-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks33099139896129067 :
    check 33099139896129067 2 (33099139896129067-1) true = true ∧
    ([2, 3, 43, 3135877, 40910801] : List Nat).all (fun q => check 33099139896129067 2 ((33099139896129067-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks78689618562013313 :
    check 78689618562013313 3 (78689618562013313-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 2, 7, 17, 5166072647191] : List Nat).all (fun q => check 78689618562013313 3 ((78689618562013313-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks116670566555814949 :
    check 116670566555814949 6 (116670566555814949-1) true = true ∧
    ([2, 2, 3, 277, 35099448422327] : List Nat).all (fun q => check 116670566555814949 6 ((116670566555814949-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks381897287251477399 :
    check 381897287251477399 3 (381897287251477399-1) true = true ∧
    ([2, 3, 3, 21216515958415411] : List Nat).all (fun q => check 381897287251477399 3 ((381897287251477399-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks523324248881263997 :
    check 523324248881263997 2 (523324248881263997-1) true = true ∧
    ([2, 2, 61, 827, 2593435927217] : List Nat).all (fun q => check 523324248881263997 2 ((523324248881263997-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks3032377486166955617 :
    check 3032377486166955617 3 (3032377486166955617-1) true = true ∧
    ([2, 2, 2, 2, 2, 1181, 80238608334223] : List Nat).all (fun q => check 3032377486166955617 3 ((3032377486166955617-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks10693124043041367173 :
    check 10693124043041367173 2 (10693124043041367173-1) true = true ∧
    ([2, 2, 7, 381897287251477399] : List Nat).all (fun q => check 10693124043041367173 2 ((10693124043041367173-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks239546731635082756009 :
    check 239546731635082756009 7 (239546731635082756009-1) true = true ∧
    ([2, 2, 2, 3, 3, 3, 31, 37, 37, 641, 40767429337] : List Nat).all (fun q => check 239546731635082756009 7 ((239546731635082756009-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks686839004064668148209 :
    check 686839004064668148209 3 (686839004064668148209-1) true = true ∧
    ([2, 2, 2, 2, 97, 4669277, 94779321227] : List Nat).all (fun q => check 686839004064668148209 3 ((686839004064668148209-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks920276633015680158629 :
    check 920276633015680158629 2 (920276633015680158629-1) true = true ∧
    ([2, 2, 19709, 11673304493070173] : List Nat).all (fun q => check 920276633015680158629 2 ((920276633015680158629-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1000214322197392009397 :
    check 1000214322197392009397 2 (1000214322197392009397-1) true = true ∧
    ([2, 2, 13, 17, 179, 6321028856880811] : List Nat).all (fun q => check 1000214322197392009397 2 ((1000214322197392009397-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1270619137968639420419 :
    check 1270619137968639420419 2 (1270619137968639420419-1) true = true ∧
    ([2, 523, 953, 4651, 321911, 851351] : List Nat).all (fun q => check 1270619137968639420419 2 ((1270619137968639420419-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2000652976442726259943 :
    check 2000652976442726259943 5 (2000652976442726259943-1) true = true ∧
    ([2, 3, 107, 100829, 30906603207119] : List Nat).all (fun q => check 2000652976442726259943 5 ((2000652976442726259943-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks9191773915533324942017 :
    check 9191773915533324942017 3 (9191773915533324942017-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 1231, 116670566555814949] : List Nat).all (fun q => check 9191773915533324942017 3 ((9191773915533324942017-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks20607566180656857380969 :
    check 20607566180656857380969 3 (20607566180656857380969-1) true = true ∧
    ([2, 2, 2, 11, 397, 743, 983, 6599, 122386373] : List Nat).all (fun q => check 20607566180656857380969 3 ((20607566180656857380969-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks42659098274048233163477 :
    check 42659098274048233163477 2 (42659098274048233163477-1) true = true ∧
    ([2, 2, 23, 14009, 33099139896129067] : List Nat).all (fun q => check 42659098274048233163477 2 ((42659098274048233163477-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks54904726896682095775063 :
    check 54904726896682095775063 3 (54904726896682095775063-1) true = true ∧
    ([2, 3, 3, 7, 7, 46957, 1325686420607663] : List Nat).all (fun q => check 54904726896682095775063 3 ((54904726896682095775063-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks66263531076090315479537 :
    check 66263531076090315479537 3 (66263531076090315479537-1) true = true ∧
    ([2, 2, 2, 2, 2351, 7673, 3515713, 65301529] : List Nat).all (fun q => check 66263531076090315479537 3 ((66263531076090315479537-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks182274992437683144830959 :
    check 182274992437683144830959 3 (182274992437683144830959-1) true = true ∧
    ([2, 3, 3, 947, 10693124043041367173] : List Nat).all (fun q => check 182274992437683144830959 3 ((182274992437683144830959-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks335475740870712679262717 :
    check 335475740870712679262717 2 (335475740870712679262717-1) true = true ∧
    ([2, 2, 101305761269, 827879225891] : List Nat).all (fun q => check 335475740870712679262717 2 ((335475740870712679262717-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks433367468103270403345633 :
    check 433367468103270403345633 5 (433367468103270403345633-1) true = true ∧
    ([2, 2, 2, 2, 2, 3, 11, 11, 43093, 865750944461089] : List Nat).all (fun q => check 433367468103270403345633 5 ((433367468103270403345633-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2187299909252197737971509 :
    check 2187299909252197737971509 2 (2187299909252197737971509-1) true = true ∧
    ([2, 2, 3, 182274992437683144830959] : List Nat).all (fun q => check 2187299909252197737971509 2 ((2187299909252197737971509-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks30888079961614792919836297 :
    check 30888079961614792919836297 5 (30888079961614792919836297-1) true = true ∧
    ([2, 2, 2, 3, 25169, 1273543, 40151344941437] : List Nat).all (fun q => check 30888079961614792919836297 5 ((30888079961614792919836297-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks748956723592276735533021961 :
    check 748956723592276735533021961 11 (748956723592276735533021961-1) true = true ∧
    ([2, 2, 2, 3, 3, 5, 13, 233, 686839004064668148209] : List Nat).all (fun q => check 748956723592276735533021961 11 ((748956723592276735533021961-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks5226859545760210116297051809 :
    check 5226859545760210116297051809 3 (5226859545760210116297051809-1) true = true ∧
    ([2, 2, 2, 2, 2, 128551, 1270619137968639420419] : List Nat).all (fun q => check 5226859545760210116297051809 3 ((5226859545760210116297051809-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks224340750594714154642472794609 :
    check 224340750594714154642472794609 11 (224340750594714154642472794609-1) true = true ∧
    ([2, 2, 2, 2, 3, 3, 3, 17, 461, 66263531076090315479537] : List Nat).all (fun q => check 224340750594714154642472794609 11 ((224340750594714154642472794609-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks271345743489953687884162964467 :
    check 271345743489953687884162964467 5 (271345743489953687884162964467-1) true = true ∧
    ([2, 3, 7, 702869, 9191773915533324942017] : List Nat).all (fun q => check 271345743489953687884162964467 5 ((271345743489953687884162964467-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1191991088777024549055070626757 :
    check 1191991088777024549055070626757 6 (1191991088777024549055070626757-1) true = true ∧
    ([2, 2, 3, 17, 97, 139, 433367468103270403345633] : List Nat).all (fun q => check 1191991088777024549055070626757 6 ((1191991088777024549055070626757-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks164120434292045922807875281210829 :
    check 164120434292045922807875281210829 3 (164120434292045922807875281210829-1) true = true ∧
    ([2, 2, 7, 23, 353, 360853, 2000652976442726259943] : List Nat).all (fun q => check 164120434292045922807875281210829 3 ((164120434292045922807875281210829-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks14868985414677067755574519178011487 :
    check 14868985414677067755574519178011487 5 (14868985414677067755574519178011487-1) true = true ∧
    ([2, 11, 21881029, 30888079961614792919836297] : List Nat).all (fun q => check 14868985414677067755574519178011487 5 ((14868985414677067755574519178011487-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks553181186463947759341564076756086681 :
    check 553181186463947759341564076756086681 13 (553181186463947759341564076756086681-1) true = true ∧
    ([2, 2, 2, 3, 5, 19, 271, 18126533, 122920729, 401812451164373] : List Nat).all (fun q => check 553181186463947759341564076756086681 13 ((553181186463947759341564076756086681-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1174455481937074273373320681478881093 :
    check 1174455481937074273373320681478881093 2 (1174455481937074273373320681478881093-1) true = true ∧
    ([2, 2, 3, 3, 66973, 11418857, 42659098274048233163477] : List Nat).all (fun q => check 1174455481937074273373320681478881093 2 ((1174455481937074273373320681478881093-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks1996574319293026264734645158514098039 :
    check 1996574319293026264734645158514098039 97 (1996574319293026264734645158514098039-1) true = true ∧
    ([2, 54319919, 13150673934943, 1397488882640107] : List Nat).all (fun q => check 1996574319293026264734645158514098039 97 ((1996574319293026264734645158514098039-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks3993148638586052529469290317028196079 :
    check 3993148638586052529469290317028196079 101 (3993148638586052529469290317028196079-1) true = true ∧
    ([2, 1996574319293026264734645158514098039] : List Nat).all (fun q => check 3993148638586052529469290317028196079 101 ((3993148638586052529469290317028196079-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks4228039734973467384143954453323972319 :
    check 4228039734973467384143954453323972319 17 (4228039734973467384143954453323972319-1) true = true ∧
    ([2, 353, 25000236054967, 239546731635082756009] : List Nat).all (fun q => check 4228039734973467384143954453323972319 17 ((4228039734973467384143954453323972319-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks7986297277172105058938580634056392159 :
    check 7986297277172105058938580634056392159 113 (7986297277172105058938580634056392159-1) true = true ∧
    ([2, 3993148638586052529469290317028196079] : List Nat).all (fun q => check 7986297277172105058938580634056392159 113 ((7986297277172105058938580634056392159-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks134768766552279272869588548199701611713 :
    check 134768766552279272869588548199701611713 5 (134768766552279272869588548199701611713-1) true = true ∧
    ([2, 2, 2, 2, 2, 2, 3, 34061308015369, 20607566180656857380969] : List Nat).all (fun q => check 134768766552279272869588548199701611713 5 ((134768766552279272869588548199701611713-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225506903 :
    check 2156300264836468365913416771195225506903 7 (2156300264836468365913416771195225506903-1) true = true ∧
    ([2, 13, 41, 2700817927, 748956723592276735533021961] : List Nat).all (fun q => check 2156300264836468365913416771195225506903 7 ((2156300264836468365913416771195225506903-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225686749 :
    check 2156300264836468365913416771195225686749 6 (2156300264836468365913416771195225686749-1) true = true ∧
    ([2, 2, 3, 3, 3, 17, 1174455481937074273373320681478881093] : List Nat).all (fun q => check 2156300264836468365913416771195225686749 6 ((2156300264836468365913416771195225686749-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225694699 :
    check 2156300264836468365913416771195225694699 2 (2156300264836468365913416771195225694699-1) true = true ∧
    ([2, 3, 89, 479569, 2776729752239, 3032377486166955617] : List Nat).all (fun q => check 2156300264836468365913416771195225694699 2 ((2156300264836468365913416771195225694699-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225787409 :
    check 2156300264836468365913416771195225787409 3 (2156300264836468365913416771195225787409-1) true = true ∧
    ([2, 2, 2, 2, 134768766552279272869588548199701611713] : List Nat).all (fun q => check 2156300264836468365913416771195225787409 3 ((2156300264836468365913416771195225787409-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225805127 :
    check 2156300264836468365913416771195225805127 5 (2156300264836468365913416771195225805127-1) true = true ∧
    ([2, 317, 240139, 179986462138877, 78689618562013313] : List Nat).all (fun q => check 2156300264836468365913416771195225805127 5 ((2156300264836468365913416771195225805127-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225833797 :
    check 2156300264836468365913416771195225833797 2 (2156300264836468365913416771195225833797-1) true = true ∧
    ([2, 2, 3, 23, 197, 176777, 224340750594714154642472794609] : List Nat).all (fun q => check 2156300264836468365913416771195225833797 2 ((2156300264836468365913416771195225833797-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225844741 :
    check 2156300264836468365913416771195225844741 7 (2156300264836468365913416771195225844741-1) true = true ∧
    ([2, 2, 3, 5, 2417, 14868985414677067755574519178011487] : List Nat).all (fun q => check 2156300264836468365913416771195225844741 7 ((2156300264836468365913416771195225844741-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225854371 :
    check 2156300264836468365913416771195225854371 2 (2156300264836468365913416771195225854371-1) true = true ∧
    ([2, 3, 5, 31, 97, 137, 643, 271345743489953687884162964467] : List Nat).all (fun q => check 2156300264836468365913416771195225854371 2 ((2156300264836468365913416771195225854371-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225854533 :
    check 2156300264836468365913416771195225854533 2 (2156300264836468365913416771195225854533-1) true = true ∧
    ([2, 2, 3, 17839, 10945587820081, 920276633015680158629] : List Nat).all (fun q => check 2156300264836468365913416771195225854533 2 ((2156300264836468365913416771195225854533-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225855671 :
    check 2156300264836468365913416771195225855671 7 (2156300264836468365913416771195225855671-1) true = true ∧
    ([2, 5, 311, 132650233, 5226859545760210116297051809] : List Nat).all (fun q => check 2156300264836468365913416771195225855671 7 ((2156300264836468365913416771195225855671-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225872227 :
    check 2156300264836468365913416771195225872227 3 (2156300264836468365913416771195225872227-1) true = true ∧
    ([2, 3, 31, 59, 585710702347, 335475740870712679262717] : List Nat).all (fun q => check 2156300264836468365913416771195225872227 3 ((2156300264836468365913416771195225872227-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225872251 :
    check 2156300264836468365913416771195225872251 3 (2156300264836468365913416771195225872251-1) true = true ∧
    ([2, 3, 5, 5, 5, 73, 151, 1301347, 205379410097, 975883888658759] : List Nat).all (fun q => check 2156300264836468365913416771195225872251 3 ((2156300264836468365913416771195225872251-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225875987 :
    check 2156300264836468365913416771195225875987 2 (2156300264836468365913416771195225875987-1) true = true ∧
    ([2, 269, 4007134239501401, 1000214322197392009397] : List Nat).all (fun q => check 2156300264836468365913416771195225875987 2 ((2156300264836468365913416771195225875987-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225876397 :
    check 2156300264836468365913416771195225876397 2 (2156300264836468365913416771195225876397-1) true = true ∧
    ([2, 2, 3, 3, 3, 3, 3, 7, 1931, 164120434292045922807875281210829] : List Nat).all (fun q => check 2156300264836468365913416771195225876397 2 ((2156300264836468365913416771195225876397-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225878563 :
    check 2156300264836468365913416771195225878563 2 (2156300264836468365913416771195225878563-1) true = true ∧
    ([2, 3, 307928087, 642731573704721, 1815846139625101] : List Nat).all (fun q => check 2156300264836468365913416771195225878563 2 ((2156300264836468365913416771195225878563-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225879793 :
    check 2156300264836468365913416771195225879793 5 (2156300264836468365913416771195225879793-1) true = true ∧
    ([2, 2, 2, 2, 3, 71, 530807, 1191991088777024549055070626757] : List Nat).all (fun q => check 2156300264836468365913416771195225879793 5 ((2156300264836468365913416771195225879793-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225881057 :
    check 2156300264836468365913416771195225881057 3 (2156300264836468365913416771195225881057-1) true = true ∧
    ([2, 2, 2, 2, 2, 67, 67, 490985491, 13148616161, 2325203384640397] : List Nat).all (fun q => check 2156300264836468365913416771195225881057 3 ((2156300264836468365913416771195225881057-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225881741 :
    check 2156300264836468365913416771195225881741 2 (2156300264836468365913416771195225881741-1) true = true ∧
    ([2, 2, 5, 73, 9337, 2880973649, 54904726896682095775063] : List Nat).all (fun q => check 2156300264836468365913416771195225881741 2 ((2156300264836468365913416771195225881741-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225882539 :
    check 2156300264836468365913416771195225882539 2 (2156300264836468365913416771195225882539-1) true = true ∧
    ([2, 1949, 553181186463947759341564076756086681] : List Nat).all (fun q => check 2156300264836468365913416771195225882539 2 ((2156300264836468365913416771195225882539-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225882629 :
    check 2156300264836468365913416771195225882629 2 (2156300264836468365913416771195225882629-1) true = true ∧
    ([2, 2, 11, 13, 47623, 151260523266829, 523324248881263997] : List Nat).all (fun q => check 2156300264836468365913416771195225882629 2 ((2156300264836468365913416771195225882629-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225882691 :
    check 2156300264836468365913416771195225882691 3 (2156300264836468365913416771195225882691-1) true = true ∧
    ([2, 3, 5, 17, 4228039734973467384143954453323972319] : List Nat).all (fun q => check 2156300264836468365913416771195225882691 3 ((2156300264836468365913416771195225882691-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225882737 :
    check 2156300264836468365913416771195225882737 3 (2156300264836468365913416771195225882737-1) true = true ∧
    ([2, 2, 2, 2, 29, 191, 11123707321, 2187299909252197737971509] : List Nat).all (fun q => check 2156300264836468365913416771195225882737 3 ((2156300264836468365913416771195225882737-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

theorem checks2156300264836468365913416771195225882931 :
    check 2156300264836468365913416771195225882931 7 (2156300264836468365913416771195225882931-1) true = true ∧
    ([2, 3, 3, 3, 5, 7986297277172105058938580634056392159] : List Nat).all (fun q => check 2156300264836468365913416771195225882931 7 ((2156300264836468365913416771195225882931-1)/q) false) = true := by
  exact ⟨by decide, by decide⟩

end A154258.Block.Lucas.Fast

#print axioms A154258.Block.Lucas.Fast.checks12487

#print axioms A154258.Block.Lucas.Fast.checks12553

#print axioms A154258.Block.Lucas.Fast.checks12781

#print axioms A154258.Block.Lucas.Fast.checks13339

#print axioms A154258.Block.Lucas.Fast.checks13873

#print axioms A154258.Block.Lucas.Fast.checks14009

#print axioms A154258.Block.Lucas.Fast.checks14051

#print axioms A154258.Block.Lucas.Fast.checks15233

#print axioms A154258.Block.Lucas.Fast.checks16427

#print axioms A154258.Block.Lucas.Fast.checks16921

#print axioms A154258.Block.Lucas.Fast.checks17027

#print axioms A154258.Block.Lucas.Fast.checks17747

#print axioms A154258.Block.Lucas.Fast.checks17749

#print axioms A154258.Block.Lucas.Fast.checks17839

#print axioms A154258.Block.Lucas.Fast.checks18311

#print axioms A154258.Block.Lucas.Fast.checks19709

#print axioms A154258.Block.Lucas.Fast.checks20509

#print axioms A154258.Block.Lucas.Fast.checks25117

#print axioms A154258.Block.Lucas.Fast.checks25169

#print axioms A154258.Block.Lucas.Fast.checks30071

#print axioms A154258.Block.Lucas.Fast.checks30467

#print axioms A154258.Block.Lucas.Fast.checks31159

#print axioms A154258.Block.Lucas.Fast.checks32191

#print axioms A154258.Block.Lucas.Fast.checks32633

#print axioms A154258.Block.Lucas.Fast.checks34721

#print axioms A154258.Block.Lucas.Fast.checks38651

#print axioms A154258.Block.Lucas.Fast.checks43093

#print axioms A154258.Block.Lucas.Fast.checks43189

#print axioms A154258.Block.Lucas.Fast.checks46957

#print axioms A154258.Block.Lucas.Fast.checks47317

#print axioms A154258.Block.Lucas.Fast.checks47623

#print axioms A154258.Block.Lucas.Fast.checks48731

#print axioms A154258.Block.Lucas.Fast.checks48857

#print axioms A154258.Block.Lucas.Fast.checks50753

#print axioms A154258.Block.Lucas.Fast.checks51427

#print axioms A154258.Block.Lucas.Fast.checks66973

#print axioms A154258.Block.Lucas.Fast.checks72101

#print axioms A154258.Block.Lucas.Fast.checks74923

#print axioms A154258.Block.Lucas.Fast.checks99131

#print axioms A154258.Block.Lucas.Fast.checks100829

#print axioms A154258.Block.Lucas.Fast.checks104639

#print axioms A154258.Block.Lucas.Fast.checks128551

#print axioms A154258.Block.Lucas.Fast.checks132701

#print axioms A154258.Block.Lucas.Fast.checks134257

#print axioms A154258.Block.Lucas.Fast.checks140263

#print axioms A154258.Block.Lucas.Fast.checks176777

#print axioms A154258.Block.Lucas.Fast.checks182821

#print axioms A154258.Block.Lucas.Fast.checks192949

#print axioms A154258.Block.Lucas.Fast.checks240139

#print axioms A154258.Block.Lucas.Fast.checks261323

#print axioms A154258.Block.Lucas.Fast.checks265403

#print axioms A154258.Block.Lucas.Fast.checks321911

#print axioms A154258.Block.Lucas.Fast.checks360853

#print axioms A154258.Block.Lucas.Fast.checks386501

#print axioms A154258.Block.Lucas.Fast.checks479569

#print axioms A154258.Block.Lucas.Fast.checks514271

#print axioms A154258.Block.Lucas.Fast.checks530807

#print axioms A154258.Block.Lucas.Fast.checks568133

#print axioms A154258.Block.Lucas.Fast.checks702869

#print axioms A154258.Block.Lucas.Fast.checks712681

#print axioms A154258.Block.Lucas.Fast.checks816271

#print axioms A154258.Block.Lucas.Fast.checks851351

#print axioms A154258.Block.Lucas.Fast.checks868867

#print axioms A154258.Block.Lucas.Fast.checks958339

#print axioms A154258.Block.Lucas.Fast.checks1029521

#print axioms A154258.Block.Lucas.Fast.checks1085407

#print axioms A154258.Block.Lucas.Fast.checks1208387

#print axioms A154258.Block.Lucas.Fast.checks1273543

#print axioms A154258.Block.Lucas.Fast.checks1301347

#print axioms A154258.Block.Lucas.Fast.checks1610347

#print axioms A154258.Block.Lucas.Fast.checks1736051

#print axioms A154258.Block.Lucas.Fast.checks1812091

#print axioms A154258.Block.Lucas.Fast.checks2715997

#print axioms A154258.Block.Lucas.Fast.checks2720897

#print axioms A154258.Block.Lucas.Fast.checks2901097

#print axioms A154258.Block.Lucas.Fast.checks3135877

#print axioms A154258.Block.Lucas.Fast.checks3137593

#print axioms A154258.Block.Lucas.Fast.checks3515713

#print axioms A154258.Block.Lucas.Fast.checks4022063

#print axioms A154258.Block.Lucas.Fast.checks4669277

#print axioms A154258.Block.Lucas.Fast.checks7250323

#print axioms A154258.Block.Lucas.Fast.checks7496519

#print axioms A154258.Block.Lucas.Fast.checks11418857

#print axioms A154258.Block.Lucas.Fast.checks16366183

#print axioms A154258.Block.Lucas.Fast.checks18126533

#print axioms A154258.Block.Lucas.Fast.checks21881029

#print axioms A154258.Block.Lucas.Fast.checks27081709

#print axioms A154258.Block.Lucas.Fast.checks27159959

#print axioms A154258.Block.Lucas.Fast.checks31436219

#print axioms A154258.Block.Lucas.Fast.checks37515437

#print axioms A154258.Block.Lucas.Fast.checks40910801

#print axioms A154258.Block.Lucas.Fast.checks54319919

#print axioms A154258.Block.Lucas.Fast.checks65301529

#print axioms A154258.Block.Lucas.Fast.checks82178851

#print axioms A154258.Block.Lucas.Fast.checks122386373

#print axioms A154258.Block.Lucas.Fast.checks122920729

#print axioms A154258.Block.Lucas.Fast.checks132650233

#print axioms A154258.Block.Lucas.Fast.checks136761283

#print axioms A154258.Block.Lucas.Fast.checks300123497

#print axioms A154258.Block.Lucas.Fast.checks307928087

#print axioms A154258.Block.Lucas.Fast.checks409708037

#print axioms A154258.Block.Lucas.Fast.checks421425689

#print axioms A154258.Block.Lucas.Fast.checks490985491

#print axioms A154258.Block.Lucas.Fast.checks888944113

#print axioms A154258.Block.Lucas.Fast.checks1439122891

#print axioms A154258.Block.Lucas.Fast.checks1769602453

#print axioms A154258.Block.Lucas.Fast.checks2700817927

#print axioms A154258.Block.Lucas.Fast.checks2880973649

#print axioms A154258.Block.Lucas.Fast.checks11123707321

#print axioms A154258.Block.Lucas.Fast.checks13148616161

#print axioms A154258.Block.Lucas.Fast.checks17981517269

#print axioms A154258.Block.Lucas.Fast.checks40767429337

#print axioms A154258.Block.Lucas.Fast.checks47389660613

#print axioms A154258.Block.Lucas.Fast.checks53398649081

#print axioms A154258.Block.Lucas.Fast.checks61362672067

#print axioms A154258.Block.Lucas.Fast.checks82787922589

#print axioms A154258.Block.Lucas.Fast.checks94779321227

#print axioms A154258.Block.Lucas.Fast.checks101305761269

#print axioms A154258.Block.Lucas.Fast.checks106797298163

#print axioms A154258.Block.Lucas.Fast.checks136951432729

#print axioms A154258.Block.Lucas.Fast.checks186141479989

#print axioms A154258.Block.Lucas.Fast.checks205379410097

#print axioms A154258.Block.Lucas.Fast.checks547805730917

#print axioms A154258.Block.Lucas.Fast.checks585710702347

#print axioms A154258.Block.Lucas.Fast.checks827879225891

#print axioms A154258.Block.Lucas.Fast.checks880761632363

#print axioms A154258.Block.Lucas.Fast.checks1419221167307

#print axioms A154258.Block.Lucas.Fast.checks1761523264727

#print axioms A154258.Block.Lucas.Fast.checks2593435927217

#print axioms A154258.Block.Lucas.Fast.checks2776729752239

#print axioms A154258.Block.Lucas.Fast.checks4367526643091

#print axioms A154258.Block.Lucas.Fast.checks5166072647191

#print axioms A154258.Block.Lucas.Fast.checks10037836235359

#print axioms A154258.Block.Lucas.Fast.checks10945587820081

#print axioms A154258.Block.Lucas.Fast.checks13150673934943

#print axioms A154258.Block.Lucas.Fast.checks15453301603559

#print axioms A154258.Block.Lucas.Fast.checks17549724211163

#print axioms A154258.Block.Lucas.Fast.checks25000236054967

#print axioms A154258.Block.Lucas.Fast.checks30906603207119

#print axioms A154258.Block.Lucas.Fast.checks34061308015369

#print axioms A154258.Block.Lucas.Fast.checks35099448422327

#print axioms A154258.Block.Lucas.Fast.checks40151344941437

#print axioms A154258.Block.Lucas.Fast.checks80238608334223

#print axioms A154258.Block.Lucas.Fast.checks151260523266829

#print axioms A154258.Block.Lucas.Fast.checks179986462138877

#print axioms A154258.Block.Lucas.Fast.checks401812451164373

#print axioms A154258.Block.Lucas.Fast.checks642731573704721

#print axioms A154258.Block.Lucas.Fast.checks865750944461089

#print axioms A154258.Block.Lucas.Fast.checks975883888658759

#print axioms A154258.Block.Lucas.Fast.checks1325686420607663

#print axioms A154258.Block.Lucas.Fast.checks1397488882640107

#print axioms A154258.Block.Lucas.Fast.checks1815846139625101

#print axioms A154258.Block.Lucas.Fast.checks2325203384640397

#print axioms A154258.Block.Lucas.Fast.checks2918326123267543

#print axioms A154258.Block.Lucas.Fast.checks4007134239501401

#print axioms A154258.Block.Lucas.Fast.checks6321028856880811

#print axioms A154258.Block.Lucas.Fast.checks11673304493070173

#print axioms A154258.Block.Lucas.Fast.checks21216515958415411

#print axioms A154258.Block.Lucas.Fast.checks33099139896129067

#print axioms A154258.Block.Lucas.Fast.checks78689618562013313

#print axioms A154258.Block.Lucas.Fast.checks116670566555814949

#print axioms A154258.Block.Lucas.Fast.checks381897287251477399

#print axioms A154258.Block.Lucas.Fast.checks523324248881263997

#print axioms A154258.Block.Lucas.Fast.checks3032377486166955617

#print axioms A154258.Block.Lucas.Fast.checks10693124043041367173

#print axioms A154258.Block.Lucas.Fast.checks239546731635082756009

#print axioms A154258.Block.Lucas.Fast.checks686839004064668148209

#print axioms A154258.Block.Lucas.Fast.checks920276633015680158629

#print axioms A154258.Block.Lucas.Fast.checks1000214322197392009397

#print axioms A154258.Block.Lucas.Fast.checks1270619137968639420419

#print axioms A154258.Block.Lucas.Fast.checks2000652976442726259943

#print axioms A154258.Block.Lucas.Fast.checks9191773915533324942017

#print axioms A154258.Block.Lucas.Fast.checks20607566180656857380969

#print axioms A154258.Block.Lucas.Fast.checks42659098274048233163477

#print axioms A154258.Block.Lucas.Fast.checks54904726896682095775063

#print axioms A154258.Block.Lucas.Fast.checks66263531076090315479537

#print axioms A154258.Block.Lucas.Fast.checks182274992437683144830959

#print axioms A154258.Block.Lucas.Fast.checks335475740870712679262717

#print axioms A154258.Block.Lucas.Fast.checks433367468103270403345633

#print axioms A154258.Block.Lucas.Fast.checks2187299909252197737971509

#print axioms A154258.Block.Lucas.Fast.checks30888079961614792919836297

#print axioms A154258.Block.Lucas.Fast.checks748956723592276735533021961

#print axioms A154258.Block.Lucas.Fast.checks5226859545760210116297051809

#print axioms A154258.Block.Lucas.Fast.checks224340750594714154642472794609

#print axioms A154258.Block.Lucas.Fast.checks271345743489953687884162964467

#print axioms A154258.Block.Lucas.Fast.checks1191991088777024549055070626757

#print axioms A154258.Block.Lucas.Fast.checks164120434292045922807875281210829

#print axioms A154258.Block.Lucas.Fast.checks14868985414677067755574519178011487

#print axioms A154258.Block.Lucas.Fast.checks553181186463947759341564076756086681

#print axioms A154258.Block.Lucas.Fast.checks1174455481937074273373320681478881093

#print axioms A154258.Block.Lucas.Fast.checks1996574319293026264734645158514098039

#print axioms A154258.Block.Lucas.Fast.checks3993148638586052529469290317028196079

#print axioms A154258.Block.Lucas.Fast.checks4228039734973467384143954453323972319

#print axioms A154258.Block.Lucas.Fast.checks7986297277172105058938580634056392159

#print axioms A154258.Block.Lucas.Fast.checks134768766552279272869588548199701611713

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225506903

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225686749

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225694699

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225787409

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225805127

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225833797

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225844741

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225854371

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225854533

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225855671

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225872227

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225872251

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225875987

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225876397

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225878563

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225879793

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225881057

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225881741

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225882539

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225882629

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225882691

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225882737

#print axioms A154258.Block.Lucas.Fast.checks2156300264836468365913416771195225882931
