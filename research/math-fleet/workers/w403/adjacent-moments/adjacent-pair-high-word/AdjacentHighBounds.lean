import AdjacentPairPrefix
import HighNine

namespace AdjacentMoments

/-- The word at exponents 3R+4 through 4R+3 contains every position except
offset three, for any hypothetical ordinary completion. -/
theorem adjacent_pair_forced_high_word (R b : Nat) (large : 4 ≤ R)
    (completion : Extends (fun _ => 1) 1 (adjacentPairTarget R b)) :
    ∃ word : List Bool, word.length=R ∧ localMask word=2^R-9 ∧
      Extends (applyBits (threeForcedPrefix R) (3*R+4) word) (4*R+4)
        (adjacentPairTarget R b) := by
  let M := 2^R
  let A := 1+9*M+24*M*M
  let B := 3+36*M+120*M*M
  let q := threeForcedPrefix R
  let K := 3*R+4
  have powerK : 2^K=16*M*M*M := by
    dsimp [K]
    rw [show 3*R+4=R+R+R+4 by omega]
    simp [M,Nat.pow_add]
    grind
  have first : q 1=A+2^K*(9+2^R*24) := by
    dsimp [q,A]
    rw [threeForcedPrefix_formula,powerK]
    dsimp [M]
    grind
  have second : q 2=1+2^R*(18+64*M+432*M*M+1536*M*M*M) := by
    dsimp [q]
    rw [threeForcedPrefix_formula]
    dsimp [M]
    grind
  have target_eq : A+B*2^(K+R+(R+4+b)) = adjacentPairTarget R b := by
    have exponent : K+R+(R+4+b) = 5*R+8+b := by dsimp [K]; omega
    dsimp only [adjacentPairTarget, A, B, M]
    rw [exponent]
  have extension := adjacent_pair_skip_to_high R b (by omega) completion
  have initial : Extends q K (A+B*2^(K+R+(R+4+b))) := by
    rw [target_eq]
    simpa only [q, K] using extension
  have high := high_word_offset_nine q K R (2*R+4) (R+4+b) A B 24
    (18+64*M+432*M*M+1536*M*M*M) large (by dsimp [K];omega)
    first second initial
  rw [target_eq] at high
  simpa only [q, K, show 3*R+4+R=4*R+4 by omega] using high

theorem adjacent_pair_forced_leading (R b : Nat) (large : 4 ≤ R)
    (completion : Extends (fun _ => 1) 1 (adjacentPairTarget R b)) :
    ∃ E : Nat, 2*E+2=7*R*R+9*R ∧
      rising 1 (R+2)*2^E ≤ adjacentPairTarget R b := by
  obtain ⟨word,length,mask,rest⟩ := adjacent_pair_forced_high_word R b large completion
  let n := R-4
  have dimension : R=n+4 := by dsimp [n];omega
  have lm : word.length=n+4 := by omega
  have mm : localMask word=2^(n+4)-9 := by simpa only [dimension] using mask
  obtain ⟨count,sum⟩ := offset_nine_count_sum n (3*R+4) word lm mm
  let E := 4*R+6+exponentSum (3*R+4) word
  have exponent : 2*E+2=7*R*R+9*R := by
    dsimp [E]
    rw [dimension] at sum ⊢
    grind
  have factorial :
      rising 1 (R+2)=rising 1 (markCount word)*
        (1+markCount word)*(2+markCount word)*(3+markCount word) := by
    rw [count,dimension]
    rw [rising,rising,rising]
    grind
  have low := threeForcedPrefix_leading R (1+markCount word)
  have scaled := Nat.mul_le_mul_left
    (2^(exponentSum (3*R+4) word)*rising 1 (markCount word)) low
  have full := complete_high_monomial word (threeForcedPrefix R) 1 (3*R+4)
  have leading :
      rising 1 (R+2)*2^E ≤ applyBits (threeForcedPrefix R) (3*R+4) word 1 := by
    calc
      _ = (2^(exponentSum (3*R+4) word)*rising 1 (markCount word))*
          (2^(4*R+6)*(1+markCount word)*(1+markCount word+1)*
            (1+markCount word+2)) := by
        rw [factorial]
        dsimp [E]
        rw [Nat.pow_add]
        grind
      _ ≤ (2^(exponentSum (3*R+4) word)*rising 1 (markCount word))*
          threeForcedPrefix R (1+markCount word) := scaled
      _ ≤ _ := full
  obtain ⟨tail,tailEq⟩ := extension_residue rest
  exact ⟨E,exponent,by omega⟩

theorem adjacentPairTarget_upper (R b : Nat) (large : 4 ≤ R) :
    adjacentPairTarget R b < 2^((5*R+8+b)+2*R+7) := by
  let M := 2^R
  let A := 1+9*M+24*M*M
  let B := 3+36*M+120*M*M
  let s := 5*R+8+b
  have Mlarge : 16 ≤ M := Nat.pow_le_pow_right (by decide : 0<2) large
  let z := M-16
  have split : M=16+z := by dsimp [z];omega
  have Abound : A<32*M*M := by dsimp [A];rw [split];grind
  have Bbound : B+1≤128*M*M := by dsimp [B];rw [split];grind
  have lowPower : 2^(2*R+5)=32*M*M := by
    rw [show 2*R+5=R+R+5 by omega]
    simp [M,Nat.pow_add]
    grind
  have lowHigh := Nat.pow_le_pow_right (by decide : 0<2)
    (show 2*R+5≤s by dsimp [s];omega)
  have Asmall : A<2^s := by rw [lowPower] at lowHigh;omega
  have largePower : 2^(s+2*R+7)=128*M*M*2^s := by
    rw [show s+2*R+7=s+(R+R+7) by omega]
    simp [M,Nat.pow_add]
    grind
  change A+B*2^s < 2^(s+2*R+7)
  rw [largePower]
  calc
    A+B*2^s < (B+1)*2^s := by grind
    _ ≤ 128*M*M*2^s := Nat.mul_le_mul_right (2^s) Bbound

/-- For every ordinary support, collision with the adjacent exceptional triple
above the earlier linear range forces this quadratic-plus-factorial bound.
The parameter f may be any integer with 2^f at most (R+2)!. -/
theorem adjacent_pair_quadratic_bound (R b f : Nat) (large : 4 ≤ R)
    (factorial : 2^f ≤ rising 1 (R+2))
    (completion : Extends (fun _ => 1) 1 (adjacentPairTarget R b)) :
    7*R*R+5*R+2*f ≤ 2*(5*R+8+b)+14 := by
  obtain ⟨E,exponent,leading⟩ := adjacent_pair_forced_leading R b large completion
  have lower := Nat.mul_le_mul_right (2^E) factorial
  have upper := adjacentPairTarget_upper R b large
  have power : 2^(E+f) ≤ adjacentPairTarget R b := by
    rw [Nat.pow_add]
    rw [Nat.mul_comm]
    exact Nat.le_trans lower leading
  have degree : E+f < (5*R+8+b)+2*R+7 := by
    by_cases yes : E+f < (5*R+8+b)+2*R+7
    · exact yes
    · have reverse := Nat.pow_le_pow_right (by decide : 0<2)
        (show (5*R+8+b)+2*R+7≤E+f by omega)
      omega
  omega

#print axioms adjacent_pair_forced_high_word
#print axioms adjacent_pair_forced_leading
#print axioms adjacentPairTarget_upper
#print axioms adjacent_pair_quadratic_bound
end AdjacentMoments
