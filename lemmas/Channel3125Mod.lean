import Init

/-! The residue obstruction for the large first exponents in the 3,125 construction. -/

namespace SunChannel3125

private def squareResidues : List Nat :=
  [0, 1, 4, 7, 9, 10, 13, 16, 19, 22, 25, 28, 31, 34, 36, 37, 40, 43,
   46, 49, 52, 55, 58, 61, 63, 64, 67, 70, 73, 76, 79]

private theorem square_mem (x : Nat) : x ^ 2 % 81 ∈ squareResidues := by
  have table : ∀ i : Fin 81, i.val ^ 2 % 81 ∈ squareResidues := by decide +kernel
  rw [Nat.pow_mod]
  exact table ⟨x % 81, Nat.mod_lt _ (by decide)⟩

private theorem residue_table : ∀ c : Fin 2, ∀ d : Fin 5,
    2 ^ c.val * 5 ^ d.val ≠ 250 →
    squareResidues.all (fun u => squareResidues.all (fun v =>
      decide (((2 ^ c.val * 5 ^ d.val) ^ 2 + u + v) % 81 ≠ 31))) = true := by
  decide +kernel

/-- In the progression 31 modulo 81, a representation whose first root is
divisible by 9 must use the second root 250, or leave the stated range. -/
theorem large_exponent_excluded (n a b c d x y : Nat) (hn : n % 81 = 31)
    (hb : 2 ≤ b) (hc : c < 2) (hd : d < 5) (hs : 2^c*5^d ≠ 250) :
    n ≠ (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 := by
  intro he
  have hdvd : 81 ∣ (2^a*3^b)^2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨(2^a*3^j)^2, ?_⟩
    simp only [Nat.pow_add, Nat.mul_pow, show (3^2)^2 = (81 : Nat) by decide]
    ac_rfl
  have htable := residue_table ⟨c, hc⟩ ⟨d, hd⟩ hs
  have hx := List.all_eq_true.mp htable _ (square_mem x)
  have hxy := of_decide_eq_true (List.all_eq_true.mp hx _ (square_mem y))
  change ((2^c*5^d)^2 + x^2 % 81 + y^2 % 81) % 81 ≠ 31 at hxy
  have hz := Nat.mod_eq_zero_of_dvd hdvd
  omega

end SunChannel3125
