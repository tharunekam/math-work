import MultiSectorLinear

/-! Exact integer endpoint tests for 17 through 57 sectors. -/
namespace MultiSectorGrowthTable
open MultiSectorLinear (num den)

def increments (r : Nat) : Nat :=
  #[2, 10, 19, 27, 35, 44, 52, 60, 69, 77, 86, 94, 102, 111, 119, 127, 136, 144, 152, 161, 169, 177, 186, 194, 203, 211, 219, 228, 236, 244, 253, 261, 269, 278, 286, 294, 303, 311, 320, 328, 336][r-17]?.getD 0

def target (r : Nat) := 419*r+702*increments r
def targetWidth (r : Nat) := 2400*r+4021*increments r

def Bounds (r : Nat) : Prop :=
  increments r ≤ 8*r ∧ 702 ≤ target r ∧ 4021 ≤ targetWidth r ∧
  target r ≤ 6285*(r-15) ∧
  num * 53^(target r-702) ≤ den * 2^(targetWidth r-4021) ∧
  den * 2^targetWidth r < num * 53^target r

instance (r : Nat) : Decidable (Bounds r) := by unfold Bounds; infer_instance

set_option exponentiation.threshold 1800000
set_option maxHeartbeats 0

private theorem row17 : Bounds 17 := by decide +kernel
private theorem row18 : Bounds 18 := by decide +kernel
private theorem row19 : Bounds 19 := by decide +kernel
private theorem row20 : Bounds 20 := by decide +kernel
private theorem row21 : Bounds 21 := by decide +kernel
private theorem row22 : Bounds 22 := by decide +kernel
private theorem row23 : Bounds 23 := by decide +kernel
private theorem row24 : Bounds 24 := by decide +kernel
private theorem row25 : Bounds 25 := by decide +kernel
private theorem row26 : Bounds 26 := by decide +kernel
private theorem row27 : Bounds 27 := by decide +kernel
private theorem row28 : Bounds 28 := by decide +kernel
private theorem row29 : Bounds 29 := by decide +kernel
private theorem row30 : Bounds 30 := by decide +kernel
private theorem row31 : Bounds 31 := by decide +kernel
private theorem row32 : Bounds 32 := by decide +kernel
private theorem row33 : Bounds 33 := by decide +kernel
private theorem row34 : Bounds 34 := by decide +kernel
private theorem row35 : Bounds 35 := by decide +kernel
private theorem row36 : Bounds 36 := by decide +kernel
private theorem row37 : Bounds 37 := by decide +kernel
private theorem row38 : Bounds 38 := by decide +kernel
private theorem row39 : Bounds 39 := by decide +kernel
private theorem row40 : Bounds 40 := by decide +kernel
private theorem row41 : Bounds 41 := by decide +kernel
private theorem row42 : Bounds 42 := by decide +kernel
private theorem row43 : Bounds 43 := by decide +kernel
private theorem row44 : Bounds 44 := by decide +kernel
private theorem row45 : Bounds 45 := by decide +kernel
private theorem row46 : Bounds 46 := by decide +kernel
private theorem row47 : Bounds 47 := by decide +kernel
private theorem row48 : Bounds 48 := by decide +kernel
private theorem row49 : Bounds 49 := by decide +kernel
private theorem row50 : Bounds 50 := by decide +kernel
private theorem row51 : Bounds 51 := by decide +kernel
private theorem row52 : Bounds 52 := by decide +kernel
private theorem row53 : Bounds 53 := by decide +kernel
private theorem row54 : Bounds 54 := by decide +kernel
private theorem row55 : Bounds 55 := by decide +kernel
private theorem row56 : Bounds 56 := by decide +kernel
private theorem row57 : Bounds 57 := by decide +kernel

/-- Each pair of comparisons uses the exact cap on both adjacent lattice points. -/
theorem bounds (r : Nat) (lo : 17≤r) (hi : r≤57) : Bounds r := by
  by_cases h17_58 : r < 37
  ·
    by_cases h17_37 : r < 27
    ·
      by_cases h17_27 : r < 22
      ·
        by_cases h17_22 : r < 19
        ·
          by_cases h17_19 : r < 18
          ·
            have h : r = 17 := by omega
            exact h ▸ row17
          ·
            have h : r = 18 := by omega
            exact h ▸ row18
        ·
          by_cases h19_22 : r < 20
          ·
            have h : r = 19 := by omega
            exact h ▸ row19
          ·
            by_cases h20_22 : r < 21
            ·
              have h : r = 20 := by omega
              exact h ▸ row20
            ·
              have h : r = 21 := by omega
              exact h ▸ row21
      ·
        by_cases h22_27 : r < 24
        ·
          by_cases h22_24 : r < 23
          ·
            have h : r = 22 := by omega
            exact h ▸ row22
          ·
            have h : r = 23 := by omega
            exact h ▸ row23
        ·
          by_cases h24_27 : r < 25
          ·
            have h : r = 24 := by omega
            exact h ▸ row24
          ·
            by_cases h25_27 : r < 26
            ·
              have h : r = 25 := by omega
              exact h ▸ row25
            ·
              have h : r = 26 := by omega
              exact h ▸ row26
    ·
      by_cases h27_37 : r < 32
      ·
        by_cases h27_32 : r < 29
        ·
          by_cases h27_29 : r < 28
          ·
            have h : r = 27 := by omega
            exact h ▸ row27
          ·
            have h : r = 28 := by omega
            exact h ▸ row28
        ·
          by_cases h29_32 : r < 30
          ·
            have h : r = 29 := by omega
            exact h ▸ row29
          ·
            by_cases h30_32 : r < 31
            ·
              have h : r = 30 := by omega
              exact h ▸ row30
            ·
              have h : r = 31 := by omega
              exact h ▸ row31
      ·
        by_cases h32_37 : r < 34
        ·
          by_cases h32_34 : r < 33
          ·
            have h : r = 32 := by omega
            exact h ▸ row32
          ·
            have h : r = 33 := by omega
            exact h ▸ row33
        ·
          by_cases h34_37 : r < 35
          ·
            have h : r = 34 := by omega
            exact h ▸ row34
          ·
            by_cases h35_37 : r < 36
            ·
              have h : r = 35 := by omega
              exact h ▸ row35
            ·
              have h : r = 36 := by omega
              exact h ▸ row36
  ·
    by_cases h37_58 : r < 47
    ·
      by_cases h37_47 : r < 42
      ·
        by_cases h37_42 : r < 39
        ·
          by_cases h37_39 : r < 38
          ·
            have h : r = 37 := by omega
            exact h ▸ row37
          ·
            have h : r = 38 := by omega
            exact h ▸ row38
        ·
          by_cases h39_42 : r < 40
          ·
            have h : r = 39 := by omega
            exact h ▸ row39
          ·
            by_cases h40_42 : r < 41
            ·
              have h : r = 40 := by omega
              exact h ▸ row40
            ·
              have h : r = 41 := by omega
              exact h ▸ row41
      ·
        by_cases h42_47 : r < 44
        ·
          by_cases h42_44 : r < 43
          ·
            have h : r = 42 := by omega
            exact h ▸ row42
          ·
            have h : r = 43 := by omega
            exact h ▸ row43
        ·
          by_cases h44_47 : r < 45
          ·
            have h : r = 44 := by omega
            exact h ▸ row44
          ·
            by_cases h45_47 : r < 46
            ·
              have h : r = 45 := by omega
              exact h ▸ row45
            ·
              have h : r = 46 := by omega
              exact h ▸ row46
    ·
      by_cases h47_58 : r < 52
      ·
        by_cases h47_52 : r < 49
        ·
          by_cases h47_49 : r < 48
          ·
            have h : r = 47 := by omega
            exact h ▸ row47
          ·
            have h : r = 48 := by omega
            exact h ▸ row48
        ·
          by_cases h49_52 : r < 50
          ·
            have h : r = 49 := by omega
            exact h ▸ row49
          ·
            by_cases h50_52 : r < 51
            ·
              have h : r = 50 := by omega
              exact h ▸ row50
            ·
              have h : r = 51 := by omega
              exact h ▸ row51
      ·
        by_cases h52_58 : r < 55
        ·
          by_cases h52_55 : r < 53
          ·
            have h : r = 52 := by omega
            exact h ▸ row52
          ·
            by_cases h53_55 : r < 54
            ·
              have h : r = 53 := by omega
              exact h ▸ row53
            ·
              have h : r = 54 := by omega
              exact h ▸ row54
        ·
          by_cases h55_58 : r < 56
          ·
            have h : r = 55 := by omega
            exact h ▸ row55
          ·
            by_cases h56_58 : r < 57
            ·
              have h : r = 56 := by omega
              exact h ▸ row56
            ·
              have h : r = 57 := by omega
              exact h ▸ row57

end MultiSectorGrowthTable
