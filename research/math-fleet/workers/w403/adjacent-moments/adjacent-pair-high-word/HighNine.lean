import HighGrowth

namespace AdjacentMoments

theorem bounded_offset_nine (L m u v : Nat) (large : 16 ≤ L) (small : m < L)
    (equation : 9+m+L*u = L*v) : m = L-9 := by
  have lower : u < v := by
    by_cases yes : u < v
    · exact yes
    · have bound := Nat.mul_le_mul_left L (show v ≤ u by omega)
      omega
  have upper : v ≤ u+1 := by
    by_cases yes : v ≤ u+1
    · exact yes
    · have bound := Nat.mul_le_mul_left L (show u+2 ≤ v by omega)
      rw [Nat.mul_add] at bound
      omega
  have step : v = u+1 := by omega
  rw [step, Nat.mul_add, Nat.mul_one] at equation
  omega

/-- A positive affine target above a prefix with offset nine forces an entire
binary word. The ordinary continuation has unrestricted length and height. -/
theorem high_word_offset_nine (q : State) (K R a b A B c w : Nat)
    (large : 4 ≤ R) (hK : K = R+a)
    (first : q 1 = A+2^K*(9+2^R*c))
    (second : q 2 = 1+2^R*w)
    (extension : Extends q K (A+B*2^(K+R+b))) :
    ∃ word : List Bool, word.length = R ∧ localMask word = 2^R-9 ∧
      Extends (applyBits q K word) (K+R) (A+B*2^(K+R+b)) := by
  obtain ⟨word, length, rest⟩ := expose_word R extension
  obtain ⟨v, hv⟩ := extension_residue rest
  obtain ⟨u, hu⟩ := linearize_high_word word q K
  let L := 2^R
  have hL : 16 ≤ L :=
    Nat.pow_le_pow_right (by decide : 0 < 2) large
  have small : localMask word < L := by
    simpa only [L, length] using localMask_lt word
  have powerK : 2^K = L*2^a := by rw [hK, Nat.pow_add]
  have normalized :
      B*L*2^b = (9+L*c)+localMask word*q 2+2^K*u+L*v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos K)
    rw [hu, first, Nat.pow_add 2 (K+R) b, Nat.pow_add 2 K R] at hv
    dsimp [L]
    grind
  have residue :
      9+localMask word+L*(c+localMask word*w+2^a*u+v) =
        L*(B*2^b) := by
    change q 2 = 1+L*w at second
    rw [second, powerK] at normalized
    grind
  have mask := bounded_offset_nine L (localMask word)
    (c+localMask word*w+2^a*u+v) (B*2^b) hL small residue
  exact ⟨word, length, mask, rest⟩

theorem offset_nine_word_shape (n : Nat) (word : List Bool)
    (length : word.length = n+4)
    (mask : localMask word = 2^(n+4)-9) :
    word = true :: true :: true :: false :: List.replicate n true := by
  apply word_unique_of_length word _ (by
    simp only [List.length_cons, List.length_replicate] <;> omega)
  simp only [localMask]
  have tail := mask_all_true n
  have power : 2^(n+4) = 16*2^n := by simp [Nat.pow_add, Nat.mul_comm]
  rw [power] at mask
  omega

theorem exponentSum_all_true (n k : Nat) :
    2*exponentSum k (List.replicate n true)+n = n*(2*k+n) := by
  induction n generalizing k with
  | zero => simp [exponentSum]
  | succ n ih =>
    rw [List.replicate_succ, exponentSum]
    have next := ih (k+1)
    grind

theorem offset_nine_count_sum (n k : Nat) (word : List Bool)
    (length : word.length = n+4)
    (mask : localMask word = 2^(n+4)-9) :
    markCount word = n+3 ∧
      2*exponentSum k word+6 = (n+3)*(2*k+n+4) := by
  rw [offset_nine_word_shape n word length mask]
  constructor
  · simp [markCount, count_replicate_true]
  · simp only [exponentSum]
    have tail := exponentSum_all_true n (k+4)
    grind

#print axioms high_word_offset_nine
#print axioms offset_nine_count_sum
end AdjacentMoments
