prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas

namespace WheelPairClass

/-- In a short interval a congruent survivor pair differs by two or four times q. -/
theorem two_or_four {a b q : Nat} (hq : 0 < q) (odd : q % 2 = 1)
    (asc : a < b) (small : b-a < 6*q)
    (same : a % q = b % q) (parity : a % 2 = b % 2) :
    b = a+2*q ∨ b = a+4*q := by
  let d := b/q-a/q
  have abq : a/q ≤ b/q := Nat.div_le_div_right (Nat.le_of_lt asc)
  have add : a/q+d = b/q := by dsimp [d]; omega
  have mult : q*(b/q) = q*(a/q)+q*d := by rw [← add, Nat.mul_add]
  have ea := Nat.mod_add_div a q
  have eb := Nat.mod_add_div b q
  have repr : b = a+q*d := by omega
  have bound : q*d < q*6 := by rw [Nat.mul_comm q 6]; omega
  have dl : d < 6 := (Nat.mul_lt_mul_left hq).1 bound
  have dpos : 0 < d := by
    by_cases hz : d = 0
    · simp [hz] at repr
      omega
    · omega
  have parity' : b%2 = (a%2 + ((q%2)*(d%2))%2)%2 := by
    calc
      b%2 = (a + q*d)%2 := congrArg (fun x => x%2) repr
      _ = _ := by rw [Nat.add_mod a (q*d) 2, Nat.mul_mod q d 2]
  rw [odd, Nat.one_mul, Nat.mod_mod] at parity'
  have even : d%2=0 := by omega
  have options : d=2 ∨ d=4 := by omega
  rcases options with e | e
  · left
    simpa [e, Nat.mul_comm] using repr
  · right
    simpa [e, Nat.mul_comm] using repr

private theorem short_subspans {a b c width : Nat} (ab : a<b) (bc : b<c)
    (span : c-a<width) : b-a<width ∧ c-b<width := by
  constructor <;> omega

private theorem adjacent_jumps {a b c q : Nat} (_positive : 0<q) (span : c-a<6*q)
    (first : b=a+2*q ∨ b=a+4*q) (second : c=b+2*q ∨ c=b+4*q) :
    b=a+2*q ∧ c=a+4*q := by
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> constructor <;> omega

private theorem residue_table {u v w : Nat} (hu : u<3) (hv : v<3) (hw : w<3) (nz : v≠0) :
    u=w ∨ (u+((2%3)*v)%3)%3=w ∨ (u+((4%3)*v)%3)%3=w := by
  have us : u=0 ∨ u=1 ∨ u=2 := by omega
  have vs : v=1 ∨ v=2 := by omega
  have ws : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases us with rfl | rfl | rfl <;> rcases vs with rfl | rfl <;>
    rcases ws with rfl | rfl | rfl <;> decide

/-- After any residue modulo 3 has been excluded, a free class cannot contain three
    survivors in a span shorter than six times its prime. -/
theorem no_three_in_class {a b c q bad : Nat} (hq : 0 < q)
    (odd : q%2=1) (unit3 : q%3 ≠ 0) (valid : bad<3)
    (asc : a<b) (asc' : b<c) (span : c-a<6*q)
    (ab : a%q=b%q) (bc : b%q=c%q)
    (op : a%2=b%2) (op' : b%2=c%2)
    (ha : a%3 ≠ bad) (hb : b%3 ≠ bad) (hc : c%3 ≠ bad) : False := by
  obtain ⟨left_span,right_span⟩ := short_subspans asc asc' span
  have h₁ := two_or_four hq odd asc left_span ab op
  have h₂ := two_or_four hq odd asc' right_span bc op'
  obtain ⟨bh,ch⟩ := adjacent_jumps hq span h₁ h₂
  have reduce (k : Nat) : (a+k*q)%3 = (a%3+((k%3)*(q%3))%3)%3 := by
    rw [Nat.add_mod a (k*q) 3, Nat.mul_mod k q 3]
  rw [bh, reduce 2] at hb
  rw [ch, reduce 4] at hc
  rcases residue_table (Nat.mod_lt a (by decide : 0<3))
      (Nat.mod_lt q (by decide : 0<3)) valid unit3 with h | h | h
  · exact ha h
  · exact hb h
  · exact hc h

#print axioms two_or_four
#print axioms no_three_in_class

end WheelPairClass
