import PrimitiveJointBudget

/-!
# Attainment in the signed primitive-sector model

Two explicit lists attain the valuation and binary bounds with the original
row counts. Every ordinary Euler factor is (p+1)/p with a certified prime p.
Within each list the valuations and the ordinary primes are pairwise distinct.
-/

namespace Erdos1052.Prime41PrimitiveChargeAttained

open PrimitiveJointBudget

/-- A natural number at least two whose only divisors are one and itself. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Trial division below any cutoff strictly larger than the square root suffices. -/
theorem prime_of_trial_division {n cutoff : Nat} (hn : 2 ≤ n) (bound : n < cutoff*cutoff)
    (checked : ∀ d : Fin cutoff, 2 ≤ d.val → n % d.val ≠ 0) : IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d divides
  obtain ⟨k, h⟩ := divides
  by_cases d1 : d = 1
  · exact Or.inl d1
  by_cases k1 : k = 1
  · exact Or.inr (by simpa [k1] using h.symm)
  have dp : 2 ≤ d := by
    cases d with
    | zero => simp at h; omega
    | succ d => omega
  have kp : 2 ≤ k := by
    cases k with
    | zero => simp at h; omega
    | succ k => omega
  by_cases dc : d < cutoff
  · exact False.elim (checked ⟨d,dc⟩ dp (Nat.mod_eq_zero_of_dvd ⟨k,h⟩))
  · have kc : k < cutoff := by
      apply Nat.lt_of_not_ge
      intro kl
      have large := Nat.mul_le_mul (Nat.le_of_not_gt dc) kl
      omega
    have kd : k ∣ n := ⟨d, h.trans (Nat.mul_comm _ _)⟩
    exact False.elim (checked ⟨k,kc⟩ kp (Nat.mod_eq_zero_of_dvd kd))

private def row (plus minus v r p : Nat) : Sector := ⟨plus, minus, 0, v, r, p+1, p⟩

private def three1 := row 1 0 1095395 5868638 53987
private def three2 := row 1 0 1098712 5886409 55399
private def three3 := row 0 1 111470 597204 54059

private def threeRows : List Sector := [three1, three2, three3]

private def seven1 := row 1 0 1151784 6170745 95339
private def seven2 := row 1 0 1168369 6259600 123083
private def seven3 := row 1 0 1175003 6295142 139291
private def seven4 := row 1 0 1181637 6330684 160409
private def seven5 := row 0 1 181127 970395 116663
private def seven6 := row 0 1 187761 1005937 131129
private def seven7 := row 0 1 194395 1041479 149689

private def sevenRows : List Sector := [seven1, seven2, seven3, seven4, seven5, seven6, seven7]

/-- Admissibility and the ordinary prime Euler factor of each signed row. -/
def PrimeEulerRow (s : Sector) : Prop :=
  Admissible s ∧ s.B = 0 ∧ s.eNum = s.eDen+1 ∧ IsPrime s.eDen ∧ 8191 < s.eDen

set_option exponentiation.threshold 800 in
private theorem row_ok (s : Sector) (bits : s.plus+s.minus ≤ 1) (active : 0 < s.v+s.plus+s.minus)
    (hb : s.B=0) (hn : s.eNum=s.eDen+1) (hp : 8191<s.eDen)
    (bound : s.eDen<401*401) (checked : ∀ d : Fin 401, 2≤d.val → s.eDen%d.val≠0)
    (lo : bottom s < top s) (hi : top s*s.eDen ≤ bottom s*s.eNum) : PrimeEulerRow s := by
  refine ⟨⟨bits, active, ?_, ?_, by omega⟩, hb, hn, prime_of_trial_division (by omega) bound checked, hp⟩
  · calc
      (q-1)*bottom s ≤ q*bottom s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < q*top s := Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (by decide))
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul (Nat.le_succ q) hi

private theorem all_cons {s : Sector} {rows : List Sector}
    (hs : PrimeEulerRow s) (ht : ∀ t ∈ rows, PrimeEulerRow t) :
    ∀ t ∈ s :: rows, PrimeEulerRow t := by
  intro t member
  rcases List.mem_cons.mp member with rfl | tail
  · exact hs
  · exact ht t tail

private theorem all_nil : ∀ t ∈ ([] : List Sector), PrimeEulerRow t := by simp

section
set_option maxRecDepth 16000
set_option exponentiation.threshold 6330684

private theorem three1_ok : PrimeEulerRow three1 := by apply row_ok <;> decide

private theorem three2_ok : PrimeEulerRow three2 := by apply row_ok <;> decide

private theorem three3_ok : PrimeEulerRow three3 := by apply row_ok <;> decide

private theorem three_ok : ∀ s ∈ threeRows, PrimeEulerRow s :=
  all_cons three1_ok (all_cons three2_ok (all_cons three3_ok (all_nil)))

private theorem seven1_ok : PrimeEulerRow seven1 := by apply row_ok <;> decide

private theorem seven2_ok : PrimeEulerRow seven2 := by apply row_ok <;> decide

private theorem seven3_ok : PrimeEulerRow seven3 := by apply row_ok <;> decide

private theorem seven4_ok : PrimeEulerRow seven4 := by apply row_ok <;> decide

private theorem seven5_ok : PrimeEulerRow seven5 := by apply row_ok <;> decide

private theorem seven6_ok : PrimeEulerRow seven6 := by apply row_ok <;> decide

private theorem seven7_ok : PrimeEulerRow seven7 := by apply row_ok <;> decide

private theorem seven_ok : ∀ s ∈ sevenRows, PrimeEulerRow s :=
  all_cons seven1_ok (all_cons seven2_ok (all_cons seven3_ok (all_cons seven4_ok (all_cons seven5_ok (all_cons seven6_ok (all_cons seven7_ok (all_nil)))))))

end

/-- A realized signed inventory with exact counts and exact binary bracket.
The lower bracket and the congruence/gap certify that the displayed exponents
can be realized alongside the valuation. -/
structure Realizes (rows : List Sector) (n plus minus D b a : Nat) : Prop where
  count : rows.length = n
  noninverse : sumBy plain rows + sumBy Sector.plus rows = plus
  positiveCount : sumBy Sector.plus rows = plus
  inverseCount : sumBy Sector.minus rows = minus
  ordinary : ∀ s ∈ rows, PrimeEulerRow s
  ambient : Ambient rows
  distinctValuations : (rows.map Sector.v).Nodup
  distinctPrimes : (rows.map Sector.eDen).Nodup
  valuation : sumBy Sector.v rows = D
  lowerBinary : 2^(b-1) < 41^D
  upperBinary : 41^D < 2^b
  gap : b+2 ≤ a
  congruence : a%4 = 2

/-- Distinct valuations also give distinct complete sector records. -/
theorem Realizes.nodup {rows : List Sector} {n p i D b a : Nat}
    (realizes : Realizes rows n p i D b a) : rows.Nodup := by
  have h := realizes.distinctValuations
  clear realizes
  induction rows with
  | nil => simp
  | cons s rows ih =>
    obtain ⟨head, tail⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hs => head (List.mem_map.mpr ⟨s, hs, rfl⟩), ih tail⟩

set_option exponentiation.threshold 12352249 in
/-- The two-positive, one-inverse list realizes all three stated thresholds. -/
theorem square_times_prime_attained :
    ∃ rows, Realizes rows 3 2 1 2305577 12352249 12352254 := by
  refine ⟨threeRows, ?_⟩
  exact ⟨by decide, by decide, by decide, by decide, three_ok, by unfold Ambient; decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Cubing a bracket with upper factor 5/4 keeps the normalized value below two. -/
private theorem triple_bracket (k r : Nat) (lo : 2^r < 41^k) (hi : 4*41^k < 5*2^r) :
    2^(3*r) < 41^(3*k) ∧ 41^(3*k) < 2^(3*r+1) := by
  have pos : 3 ≠ 0 := by decide
  have lower := Nat.pow_lt_pow_left lo pos
  have upper := Nat.pow_lt_pow_left hi pos
  rw [Nat.mul_pow, Nat.mul_pow] at upper
  have three : 5^3 ≤ 4^3*2 := by decide
  have scaled := Nat.lt_of_lt_of_le upper (Nat.mul_le_mul_right ((2^r)^3) three)
  rw [Nat.mul_assoc] at scaled
  have out := Nat.lt_of_mul_lt_mul_left scaled
  rw [Nat.pow_add_one, Nat.mul_comm 3 r, Nat.mul_comm 3 k, Nat.pow_mul, Nat.pow_mul]
  exact ⟨lower, (Nat.mul_comm 2 _ ▸ out)⟩

private theorem triple_bracket_at (k r D b : Nat) (hd : D=3*k) (hb : b=3*r+1)
    (lo : 2^r < 41^k) (hi : 4*41^k < 5*2^r) :
    2^(b-1) < 41^D ∧ 41^D < 2^b := by
  have ht : b-1=3*r := by omega
  rw [ht,hd,hb]
  exact triple_bracket k r lo hi

set_option exponentiation.threshold 9357993 in
private theorem seven_binary : 2^(28073980-1) < 41^5240076 ∧ 41^5240076 < 2^28073980 :=
  triple_bracket_at 1746692 9357993 5240076 28073980 rfl rfl (by decide) (by decide)


/-- The four-positive, three-inverse list realizes all three stated thresholds. -/
theorem squarefree_three_attained :
    ∃ rows, Realizes rows 7 4 3 5240076 28073980 28073982 := by
  refine ⟨sevenRows, ?_⟩
  exact ⟨by decide, by decide, by decide, by decide, seven_ok, by unfold Ambient; decide,
    by decide, by decide, by decide, seven_binary.1, seven_binary.2, by decide, by decide⟩

#print axioms square_times_prime_attained
#print axioms squarefree_three_attained

end Erdos1052.Prime41PrimitiveChargeAttained
