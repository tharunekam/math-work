import ResidualFull

/-! Extend the exact gcd tests for residual cofactors of both level-18 seeds. -/

namespace SeedResidual2501

set_option exponentiation.threshold 1600000

/-- The sixteen blocks cover the 368 integers congruent to one modulo four
between 1029 and 2497, inclusive. -/
def block (i : Nat) := (List.range 23).map (fun j => 4*(257+23*i+j)+1)

macro "certify " name:ident " at " index:num : command =>
  `(private theorem $name : (block $index).all ResidualTable.excludes = true := by decide +kernel)

certify block00 at 0
certify block01 at 1
certify block02 at 2
certify block03 at 3
certify block04 at 4
certify block05 at 5
certify block06 at 6
certify block07 at 7
certify block08 at 8
certify block09 at 9
certify block10 at 10
certify block11 at 11
certify block12 at 12
certify block13 at 13
certify block14 at 14
certify block15 at 15

private theorem blocks (i : Nat) (hi : i<16) : (block i).all ResidualTable.excludes=true :=
  match i with
  | 0 => block00
  | 1 => block01
  | 2 => block02
  | 3 => block03
  | 4 => block04
  | 5 => block05
  | 6 => block06
  | 7 => block07
  | 8 => block08
  | 9 => block09
  | 10 => block10
  | 11 => block11
  | 12 => block12
  | 13 => block13
  | 14 => block14
  | 15 => block15
  | n+16 => by omega

theorem gcd_one {c : Nat} (small : c ≤ 2497) (residue : c%4=1) :
    Nat.gcd ResidualTable.modulus ((2*c)^ResidualTable.exponent-1)=1 := by
  by_cases old : c ≤ 1025
  · exact ResidualFull.entry old residue
  · let t := c/4-257
    have upper : t<368 := by dsimp [t]; omega
    have hblock := blocks (t/23) (by omega)
    have member : c ∈ block (t/23) := by
      refine List.mem_map.mpr ⟨t%23,List.mem_range.mpr (by omega),?_⟩
      dsimp [t]
      omega
    exact beq_iff_eq.mp ((List.all_eq_true.mp hblock) c member)

/-- Every admissible residual cofactor is at least 2501. -/
theorem bound {q c s : Nat} (large : 1<q) (divisor : q∣53^786432+1)
    (residue : q%524288=1) (form : q+1=2*c*53^s) : 2501 ≤ c := by
  have congr := ResidualCofactor.mod_four residue form
  by_cases done_ : 2501 ≤ c
  · exact done_
  · have g := gcd_one (by omega : c≤2497) congr
    exact False.elim (ResidualCofactor.excluded_by_gcd large divisor g form)

end SeedResidual2501
