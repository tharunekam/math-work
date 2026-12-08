prelude
import ModulusBlocks
import Init.Data.Int.Order

namespace DenseSidon.MixedRadix

private theorem residue_factor (qs : List Nat) (cop : coprimeChain qs) {a b : Nat}
    (mods : ∀ q, q ∈ qs → a % q = b % q) : qs.prod ∣ a-b := by
  induction qs with
  | nil => exact Nat.one_dvd _
  | cons q qs ih =>
    apply cop.1.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (mods q (List.mem_cons_self ..)))
    · exact ih cop.2 (fun r hr => mods r (List.mem_cons_of_mem q hr))

/-- A collision supplies a signed quotient, with its size controlled without
division or rounding. -/
theorem signed_residue_gap (qs : List Nat) (cop : coprimeChain qs) {a b : Nat}
    (mods : ∀ q, q ∈ qs → a % q = b % q) :
    ∃ z : Int, (a:Int)-b = (qs.prod:Int)*z ∧ qs.prod*z.natAbs ≤ max a b := by
  by_cases le : b≤a
  · obtain ⟨u,hu⟩ := residue_factor qs cop mods
    refine ⟨(u:Nat),?_,?_⟩
    · rw [←Int.ofNat_sub le,←Int.natCast_mul,hu]
    · change qs.prod*u ≤ max a b
      omega
  · obtain ⟨u,hu⟩ := residue_factor qs cop (fun q hq => (mods q hq).symm)
    refine ⟨-(u:Int),?_,?_⟩
    · rw [←Int.neg_mul_eq_mul_neg,←Int.natCast_mul,←hu,Int.ofNat_sub (by omega)]
      omega
    · simp only [Int.natAbs_neg,Int.natAbs_natCast]; omega

/-- In a nontrivial repeated sum the large prime label divides a nonzero
integer recovered from the two signed residue quotients and the opposite small
label. This is the encoding counted in Cilleruelo's deletion argument. -/
theorem collision_divisor (lo hi : List Nat) (cl : coprimeChain lo) (ch : coprimeChain hi)
    {a b c d : Nat} (ap : 0<a) (bd : b≠d) (ac : a≠c) (products : a*b≠c*d)
    (lmod : ∀ q, q∈lo → (a*b)%q=(c*d)%q)
    (hmod : ∀ q, q∈hi → c%q=a%q) :
    ∃ u v : Int, u≠0 ∧ v≠0 ∧
      lo.prod*u.natAbs ≤ max (a*b) (c*d) ∧ hi.prod*v.natAbs ≤ max c a ∧
      let s := (lo.prod:Int)*u + (hi.prod:Int)*v*d
      s≠0 ∧ (a:Int) ∣ s := by
  obtain ⟨u,hu,lu⟩ := signed_residue_gap lo cl lmod
  obtain ⟨v,hv,lv⟩ := signed_residue_gap hi ch hmod
  have une : u≠0 := by intro h; rw [h,Int.mul_zero] at hu; omega
  have vne : v≠0 := by intro h; rw [h,Int.mul_zero] at hv; omega
  refine ⟨u,v,une,vne,lu,lv,?_⟩
  dsimp only
  have identity : (lo.prod:Int)*u+(hi.prod:Int)*v*d = (a:Int)*((b:Int)-d) := by
    rw [←hu,←hv,Int.sub_mul,Int.mul_sub,Int.natCast_mul,Int.natCast_mul]
    omega
  rw [identity]
  refine ⟨?_,⟨_,rfl⟩⟩
  intro hz
  rcases Int.mul_eq_zero.mp hz with h | h <;> omega

/-- At label exponent 408/985 every collision has a narrow range of small heights.
The two free signed coefficients together with the smaller label fit within
the binary exponent 239X/577, leaving a gap of X/568345 below the prime supply. -/
theorem alteration_exponent {X Y U V B : Nat} (ratio : 577*Y < 408*X)
    (small : 985*(U+Y) ≤ 408*(X+Y)) (large : 985*(V+X) ≤ 408*X+985*Y)
    (label : 985*B ≤ 408*Y) : 577*(U+V+B) < 239*X := by omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.signed_residue_gap
#print axioms DenseSidon.MixedRadix.collision_divisor
#print axioms DenseSidon.MixedRadix.alteration_exponent
