import HighGrowth

namespace AdjacentMoments

def adjacentPairTarget (R b : Nat) : Nat :=
  let M := 2^R
  (1+9*M+24*M*M)+(3+36*M+120*M*M)*2^(5*R+8+b)

def threeForcedPrefix (R : Nat) : State :=
  insertWeight (insertWeight (insertWeight (fun _ => 1) R) (R+3)) (2*R+3)

theorem threeForcedPrefix_formula (R d : Nat) :
    threeForcedPrefix R d =
      1+d*(9*2^R+8*2^R*2^R) +
      d*(d+1)*(8*2^R*2^R+72*2^R*2^R*2^R) +
      d*(d+1)*(d+2)*64*2^R*2^R*2^R*2^R := by
  have p3 : 2^(R+3)=8*2^R := by simp [Nat.pow_add,Nat.mul_comm]
  have p23 : 2^(2*R+3)=8*2^R*2^R := by
    rw [show 2*R+3=R+R+3 by omega]
    simp [Nat.pow_add]
    grind
  simp only [threeForcedPrefix,insertWeight,p3,p23]
  grind

theorem threeForcedPrefix_leading (R d : Nat) :
    2^(4*R+6)*d*(d+1)*(d+2) ≤ threeForcedPrefix R d := by
  have power : 2^(4*R+6)=64*2^R*2^R*2^R*2^R := by
    rw [show 4*R+6=R+R+R+R+6 by omega]
    simp [Nat.pow_add]
    grind
  rw [threeForcedPrefix_formula,power]
  grind

/-- Every ordinary completion beyond the prior linear range begins with the
three displayed weights. There is no bound on its later exponents or size. -/
theorem adjacent_pair_three_forced (R b : Nat) (positive : 1 ≤ R)
    (completion : Extends (fun _ => 1) 1 (adjacentPairTarget R b)) :
    Extends (threeForcedPrefix R) (2*R+4) (adjacentPairTarget R b) := by
  let M := 2^R
  let B := 3+36*M+120*M*M
  let y := adjacentPairTarget R b
  let q0 : State := fun _ => 1
  let q1 := insertWeight q0 R
  let q2 := insertWeight q1 (R+3)
  have Mdouble : M=2*2^(R-1) := by
    dsimp [M]
    calc
      2^R = 2^((R-1)+1) := congrArg (fun n : Nat => 2^n) (by omega)
      _ = 2*2^(R-1) := by rw [Nat.pow_succ,Nat.mul_comm]
  have p3 : 2^(R+3)=8*M := by simp [M,Nat.pow_add,Nat.mul_comm]
  have p23 : 2^(2*R+3)=8*M*M := by
    rw [show 2*R+3=R+R+3 by omega]
    simp [M,Nat.pow_add]
    grind
  have high0 : 2^(5*R+8+b)=M*2*2^(4*R+7+b) := by
    rw [show 5*R+8+b=R+1+(4*R+7+b) by omega,Nat.pow_add,Nat.pow_succ]
  have high1 : 2^(5*R+8+b)=2^(R+3)*2*2^(4*R+4+b) := by
    rw [show 5*R+8+b=(R+3)+1+(4*R+4+b) by omega,Nat.pow_add,Nat.pow_succ]
  have high2 : 2^(5*R+8+b)=2^(2*R+3)*2*2^(3*R+4+b) := by
    rw [show 5*R+8+b=(2*R+3)+1+(3*R+4+b) by omega,Nat.pow_add,Nat.pow_succ]
  have yformula : y=1+9*M+24*M*M+B*2^(5*R+8+b) := rfl
  have q11 : q1 1=1+M := by simp [q1,q0,insertWeight,M]
  have q12 : q1 2=2*M+1 := by simp [q1,q0,insertWeight,M,Nat.add_comm]
  have q21 : q2 1=1+9*M+16*M*M := by
    simp [q2,q1,q0,insertWeight,p3]
    grind
  have q22 : q2 2=2*(9*M+24*M*M)+1 := by
    simp [q2,q1,q0,insertWeight,p3]
    grind
  have first : Extends q1 (R+1) y :=
    exact_next_weight completion (e:=R) (a:=4+12*M+B*2^(4*R+7+b))
      (by change y=1+M*_;rw [yformula,high0];grind) (b:=0) rfl
  have second : Extends q2 (R+4) y := by
    apply exact_next_weight first (e:=R+3)
      (a:=3*2^(R-1)+B*2^(4*R+4+b)) (b:=M)
    · rw [q11,yformula,high1,p3,Mdouble]
      grind
    · exact q12
  have third : Extends (insertWeight q2 (2*R+3)) (2*R+4) y := by
    apply exact_next_weight second (e:=2*R+3)
      (a:=B*2^(3*R+4+b)) (b:=9*M+24*M*M)
    · rw [q21,yformula,high2,p23]
      grind
    · exact q22
  exact third

theorem applyBits_all_false (n : Nat) (q : State) (k : Nat) :
    applyBits q k (List.replicate n false)=q := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,applyBits] using ih (k+1)

/-- The next R positions vanish before the offset-nine high word begins. -/
theorem adjacent_pair_skip_to_high (R b : Nat) (positive : 1 ≤ R)
    (completion : Extends (fun _ => 1) 1 (adjacentPairTarget R b)) :
    Extends (threeForcedPrefix R) (3*R+4) (adjacentPairTarget R b) := by
  let M := 2^R
  let A := 1+9*M+24*M*M
  let B := 3+36*M+120*M*M
  let K := 3*R+4
  let q := threeForcedPrefix R
  let y := adjacentPairTarget R b
  let C := B*2^(2*R+4+b)
  let D := 9+24*M
  have powerK : 2^K=16*M*M*M := by
    dsimp [K]
    rw [show 3*R+4=R+R+R+4 by omega]
    simp [M,Nat.pow_add]
    grind
  have first : q 1=A+2^K*D := by
    dsimp [q,A,D]
    rw [threeForcedPrefix_formula,powerK]
    dsimp [M]
    grind
  have second : q 2=2*(9*M+32*M*M+216*M*M*M+768*M*M*M*M)+1 := by
    dsimp [q]
    rw [threeForcedPrefix_formula]
    dsimp [M]
    grind
  have target : y=A+2^K*C := by
    have exponent : 5*R+8+b=K+(2*R+4+b) := by dsimp [K];omega
    dsimp [y,adjacentPairTarget,C,A,B,M]
    rw [exponent,Nat.pow_add]
    grind
  have short := adjacent_pair_three_forced R b positive completion
  obtain ⟨tail,tailEq⟩ := extension_residue short
  change y=q 1+2^(2*R+4)*tail at tailEq
  have ordered : D ≤ C := by
    by_cases yes : D ≤ C
    · exact yes
    · have strict := Nat.mul_lt_mul_of_pos_left (show C<D by omega) (Nat.two_pow_pos K)
      rw [target,first] at tailEq
      omega
  have matching : y=q 1+2^K*(C-D) := by
    have split : C=D+(C-D) := by omega
    calc
      y = A+2^K*C := target
      _ = A+2^K*(D+(C-D)) := congrArg (fun n => A+2^K*n) split
      _ = q 1+2^K*(C-D) := by rw [first, Nat.mul_add] <;> omega
  have after := extend_matching_word (List.replicate R false) (q:=q) (k:=2*R+4)
    ⟨9*M+32*M*M+216*M*M*M+768*M*M*M*M,second⟩ short
    ⟨C-D,by simpa only [applyBits_all_false,List.length_replicate,
      show 2*R+4+R=K by dsimp [K];omega] using matching⟩
  simpa only [applyBits_all_false,List.length_replicate,
    show 2*R+4+R=3*R+4 by omega] using after

#print axioms adjacent_pair_three_forced
#print axioms adjacent_pair_skip_to_high
end AdjacentMoments
