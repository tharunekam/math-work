import Init

/-! Absorbing the logarithmic factor and a small power of the modulus in
the quantitative dyadic count. All estimates use natural exponents. -/

namespace SunDyadicExponent

private theorem eventually_pow_le_two_pow (d : Nat) :
    ∃ H : Nat, ∀ n ≥ H, (n+1)^d ≤ 2^n := by
  let B := d+1
  have bp : 0<B := by simp [B]
  refine ⟨B*(B*d),?_⟩
  intro n hn
  let t := n / B
  have rem := Nat.mod_add_div n B
  have lt := Nat.mod_lt n bp
  have tlarge : B*d ≤ t := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    simpa only [Nat.mul_comm (B*d) B] using hn
  have nbound : n+1 ≤ B*(t+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    change n+1 ≤ B*(n/B)+B
    omega
  have blocks : B*t ≤ n := by
    change B*(n/B) ≤ n
    omega
  have exps : B*d + t*d ≤ n := by
    have bt : B*t = t*d+t := by
      dsimp [B]
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d t]
    omega
  calc
    (n+1)^d ≤ (B*(t+1))^d := Nat.pow_le_pow_left nbound d
    _ ≤ (2^B*2^t)^d := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.succ_le_of_lt Nat.lt_two_pow_self)) d
    _ = 2^(B*d+t*d) := by rw [← Nat.pow_add,← Nat.pow_mul,Nat.add_mul]
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) exps

/-- A count losing a constant, four powers of the working modulus, and one
binary logarithm gives every fixed exponent below one. -/
theorem eventual_absorb (C d : Nat) (hd : 0 < d) :
    ∃ B : Nat, ∀ X ≥ B, ∀ G k N : Nat,
      G^(12*d) < X → k ≤ X.log2+3 → X ≤ N*C*G^4*(k+1) →
      X^(d-1) ≤ N^d := by
  obtain ⟨H,lim⟩ := eventually_pow_le_two_pow (d*3)
  refine ⟨max (2^H) ((4*C)^(d*3)+1),?_⟩
  intro X large G k N small lk count
  have hH := Nat.le_trans (Nat.le_max_left ..) large
  have hC := Nat.le_trans (Nat.le_max_right ..) large
  have pos : 0<X := by omega
  have loglarge : H ≤ X.log2 := by
    apply Nat.le_of_not_gt
    intro bad
    have rhs := Nat.pow_le_pow_right (n:=2) (by decide) (show X.log2+1 ≤ H by omega)
    have lhs : X < 2^(X.log2+1) := Nat.lt_log2_self
    omega
  have lpower : (X.log2+1)^(d*3) ≤ X :=
    Nat.le_trans (lim _ loglarge) (Nat.log2_self_le (by omega))
  have gpower : G^(4*(d*3)) ≤ X := by
    rw [show 4*(d*3)=12*d by omega]
    exact Nat.le_of_lt small
  let coef := (4*C)*G^4*(X.log2+1)
  have coeff : coef^d ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      (coef^d)^3 = (4*C)^(d*3)*G^(4*(d*3))*(X.log2+1)^(d*3) := by
        simp only [coef,← Nat.pow_mul,Nat.mul_pow,Nat.mul_assoc]
      _ ≤ X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (by omega) gpower) lpower
      _ = X^3 := by simp [Nat.pow_succ]
  have enlarged : X ≤ N*coef := by
    apply Nat.le_trans count
    calc
      N*C*G^4*(k+1) ≤ N*C*G^4*(4*(X.log2+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = N*coef := by dsimp [coef]; ac_rfl
  have lifted := Nat.pow_le_pow_left enlarged d
  rw [Nat.mul_pow] at lifted
  have bound := Nat.le_trans lifted (Nat.mul_le_mul_left _ coeff)
  apply Nat.le_of_mul_le_mul_right _ pos
  have eq : X^(d-1)*X = X^d := by
    rw [← Nat.pow_succ,show (d-1).succ=d by omega]
  rwa [eq]

/-- The dense grid and the bound on its collision bins give one explicit
loss in the count of distinct values. -/
theorem energy_to_count (X G P N k : Nat) (hX : 0<X) (hG : 0<G)
    (grid : X ≤ 1024*G^2*P)
    (energy : P^2 ≤ N*(P+16*(k+1)*4^k))
    (bin : 2^k ≤ 8*X.sqrt) :
    X ≤ N*(2^33)*G^4*(k+1) := by
  have four : 4^k ≤ 64*X := by
    calc
      4^k = (2^k)^2 := by rw [← Nat.pow_mul,Nat.mul_comm k 2,Nat.pow_mul]
      _ ≤ (8*X.sqrt)^2 := Nat.pow_le_pow_left bin 2
      _ = 64*(X.sqrt*X.sqrt) := by rw [Nat.mul_pow,Nat.pow_two X.sqrt]
      _ ≤ 64*X := Nat.mul_le_mul_left _ (Nat.sqrt_le X)
  have loss {U : Nat} (p : P≤U) (x : X≤U) :
      P+16*(k+1)*4^k ≤ 1025*(k+1)*U := by
    have wide := Nat.mul_le_mul_left (16*(k+1)) (Nat.le_trans four (Nat.mul_le_mul_left 64 x))
    have eq : 16*(k+1)*(64*U) = 1024*((k+1)*U) := by
      change 16*(k+1)*(64*U) = (16*64)*((k+1)*U)
      ac_rfl
    rw [eq] at wide
    have lower : U ≤ (k+1)*U := by rw [Nat.succ_mul]; omega
    calc
      P+16*(k+1)*4^k ≤ (k+1)*U+1024*((k+1)*U) := Nat.add_le_add (Nat.le_trans p lower) wide
      _ = 1025*(k+1)*U := by rw [Nat.mul_assoc 1025 (k+1) U]; omega
  by_cases p : P≤X
  · have e := Nat.le_trans energy (Nat.mul_le_mul_left N (loss p (Nat.le_refl ..)))
    have xx := Nat.pow_le_pow_left grid 2
    have e' := Nat.mul_le_mul_left ((1024*G^2)^2) e
    rw [Nat.mul_pow (1024*G^2) P 2] at xx
    have xbound := Nat.le_trans xx e'
    have scale : (1024*G^2)^2*(N*(1025*(k+1)*X)) =
        ((1024^2*1025)*(N*G^4*(k+1)))*X := by
      rw [Nat.mul_pow,← Nat.pow_mul]
      change 1024^2*G^4*(N*(1025*(k+1)*X)) = _
      ac_rfl
    rw [scale,Nat.pow_two] at xbound
    have val := Nat.le_of_mul_le_mul_right xbound hX
    calc
      X ≤ (1024^2*1025)*(N*G^4*(k+1)) := val
      _ ≤ 2^33*(N*G^4*(k+1)) := Nat.mul_le_mul_right _ (by decide)
      _ = N*(2^33)*G^4*(k+1) := by ac_rfl
  · have px : X≤P := by omega
    have e := Nat.le_trans energy (Nat.mul_le_mul_left N (loss (Nat.le_refl ..) px))
    rw [Nat.pow_two,← Nat.mul_assoc N (1025*(k+1)) P] at e
    have val := Nat.le_of_mul_le_mul_right e (show 0<P by omega)
    have gp : 1 ≤ G^4 := Nat.pow_pos hG
    have const : 1025 ≤ 2^33*G^4 := by
      calc
        1025 ≤ 2^33 := by decide
        _ ≤ 2^33*G^4 := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^33) gp
    calc
      X ≤ N*(1025*(k+1)) := Nat.le_trans px val
      _ ≤ N*((2^33*G^4)*(k+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ const)
      _ = _ := by ac_rfl

/-- Applying the packed collision bound directly to the mass of the grid. -/
theorem energy_to_values (X G P N B : Nat) (hX : 0<X)
    (grid : X ≤ 1024*G^2*P) (energy : P^2 ≤ N*B)
    (bins : B ≤ 512*X*(X.log2+4)) :
    X ≤ N*(2^33)*G^4*(X.log2+4) := by
  have xx := Nat.pow_le_pow_left grid 2
  rw [Nat.mul_pow (1024*G^2) P 2] at xx
  have scaled := Nat.mul_le_mul_left ((1024*G^2)^2)
    (Nat.le_trans energy (Nat.mul_le_mul_left N bins))
  have eq : (1024*G^2)^2*(N*(512*X*(X.log2+4))) =
      (1024^2*512)*(N*G^4*(X.log2+4))*X := by
    rw [Nat.mul_pow,← Nat.pow_mul]
    change 1024^2*G^4*(N*(512*X*(X.log2+4))) = _
    ac_rfl
  have ub := Nat.le_trans xx scaled
  rw [eq,Nat.pow_two] at ub
  have val := Nat.le_of_mul_le_mul_right ub hX
  calc
    X ≤ (1024^2*512)*(N*G^4*(X.log2+4)) := val
    _ ≤ 2^33*(N*G^4*(X.log2+4)) := Nat.mul_le_mul_right _ (by decide)
    _ = N*(2^33)*G^4*(X.log2+4) := by ac_rfl

end SunDyadicExponent

#print axioms SunDyadicExponent.eventual_absorb
#print axioms SunDyadicExponent.energy_to_count

#print axioms SunDyadicExponent.energy_to_values
