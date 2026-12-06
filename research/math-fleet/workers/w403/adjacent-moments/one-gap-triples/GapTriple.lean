import ExactNextWeight

/-
Independent reproof of the c=a+3 subcase of @YizhiJiao's earlier
Triples.tripleRange, merged in upstream PR141573 on 2026-12-03.
The prior theorem covers a+2 ≤ c ≤ 5*a+11 for every ordinary support.
-/

namespace AdjacentMoments

def gapTripleTarget (R : Nat) : Nat :=
  insertWeight (insertWeight (insertWeight (fun _ => 1) R) (R+1)) (R+3) 3

/-- An adjacent pair followed by one missing exponent rules out every ordinary
support. The first three forced ordinary weights already exceed the target. -/
theorem gap_three_large (R : Nat) (large : 3 ≤ R) :
    ¬ Extends (fun _ => 1) 1 (gapTripleTarget R) := by
  let M := 2^R
  let K := 2^(R-3)
  let q0 : State := fun _ => 1
  let q1 := insertWeight q0 R
  let q2 := insertWeight q1 (R+5)
  let y := gapTripleTarget R
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hMK : M = 8*K := by
    change 2^R = 8*2^(R-3)
    calc
      _ = 2^((R-3)+3) := congrArg (fun j : Nat => 2^j) (by omega)
      _ = _ := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have p1 : 2^(R+1) = 2*M := by simp [M, Nat.pow_add, Nat.mul_comm]
  have p3 : 2^(R+3) = 8*M := by simp [M, Nat.pow_add, Nat.mul_comm]
  have p5 : 2^(R+5) = 32*M := by simp [M, Nat.pow_add, Nat.mul_comm]
  have q11 : q1 1 = 1+M := by simp [q1, q0, insertWeight, M]
  have q12 : q1 2 = 2*M+1 := by
    simp [q1, q0, insertWeight, M, Nat.add_comm]
  have q21 : q2 1 = 1+33*M+64*M*M := by
    simp [q2, q1, q0, insertWeight, p5]
    grind
  have q22 : q2 2 = 2*(33*M+96*M*M)+1 := by
    simp [q2, q1, q0, insertWeight, p5]
    grind
  have hy : y = 1+33*M+312*M*M+960*M*M*M := by
    simp [y, gapTripleTarget, insertWeight, p1, p3]
    grind
  intro extension
  have h1 : Extends q1 (R+1) y :=
    exact_next_weight extension (a := 16+156*M+480*M*M) (e := R)
      (by change y = 1+M*_; grind) (b := 0) rfl
  have h2 : Extends q2 (R+5+1) y :=
    exact_next_weight h1 (a := 39*K+15*M*M) (e := R+5)
      (by rw [q11, p5]; grind) q12
  let e := R+R+3
  have pe : 2^e = 8*M*M := by
    simp [e, Nat.pow_add, M]
    grind
  have hd : y = q2 1+2^e*(31+120*M) := by
    rw [q21, pe]
    grind
  have h3 : Extends (insertWeight q2 e) (e+1) y :=
    exact_next_weight h2 (a := 15+60*M) (e := e)
      (by rw [q21, pe]; grind) q22
  obtain ⟨n, hn⟩ := extension_residue h3
  change y = q2 1+1*2^e*q2 2+2^(e+1)*n at hn
  rw [Nat.one_mul] at hn
  have square : M ≤ M*M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (Nat.succ_le_of_lt hM)
  have greater : 31+120*M < q2 2 := by rw [q22]; omega
  have strict := Nat.mul_lt_mul_of_pos_left greater (Nat.pow_pos (by decide) : 0 < 2^e)
  omega

/-- This exceptional triple is excluded at every nonnegative translate, with
no cardinality, parity or upper-exponent restriction on the ordinary support. -/
theorem gap_three_all_shifts (R : Nat) :
    ¬ Extends (fun _ => 1) 1 (gapTripleTarget R) := by
  cases R with
  | zero =>
    apply rejected_no_extension 1
    decide
  | succ R =>
    cases R with
    | zero =>
      apply rejected_no_extension 9
      decide
    | succ R =>
      cases R with
      | zero =>
        apply rejected_no_extension 15
        decide
      | succ R =>
        apply gap_three_large
        omega

#print axioms gap_three_all_shifts
end AdjacentMoments
