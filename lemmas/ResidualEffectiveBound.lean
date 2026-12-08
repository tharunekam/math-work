import Init

set_option warningAsError true

namespace ResidualEffectiveBound

/-- Denominator and numerator of the Euler product on a list. -/
def denominator : List Nat → Nat
  | [] => 1
  | p :: ps => p * denominator ps

def numerator : List Nat → Nat
  | [] => 1
  | p :: ps => (p+1) * numerator ps

theorem numerator_pos (ps : List Nat) : 0 < numerator ps := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (by omega) ih

theorem denominator_le (ps : List Nat) : denominator ps ≤ numerator ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

/-- Integer form of the bound on one minus a product of factors p/(p+1). -/
theorem product_loss (L : Nat) (ps : List Nat) (h : ∀ p ∈ ps, L ≤ p+1) :
    L * numerator ps ≤ L * denominator ps + ps.length * numerator ps := by
  induction ps with
  | nil => simp [numerator, denominator]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [numerator, denominator, List.length_cons]
    calc
      L * ((p+1)*numerator ps) = p*(L*numerator ps) + L*numerator ps := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
      _ ≤ p*(L*denominator ps+ps.length*numerator ps)+(p+1)*numerator ps :=
        Nat.add_le_add (Nat.mul_le_mul_left p hh) (Nat.mul_le_mul_right _ hp)
      _ ≤ L*(p*denominator ps)+(ps.length+1)*((p+1)*numerator ps) := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
        omega

private theorem numerator_parameter_gt (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) : D < N := by
  apply Nat.lt_of_not_ge
  intro hh
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_right b hh) (denominator_le ps)
  have hlt : D*b*numerator ps < D*(b+1)*numerator ps :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hD) (numerator_pos ps)
  omega

/-- A large parameter forces at least one small factor, even allowing repeats. -/
theorem exists_small_factor (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hb : 2*N < b+1) (hk : 0 < ps.length)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    ∃ p ∈ ps, p+1 < 2*N*ps.length := by
  classical
  apply Classical.byContradiction
  intro hn
  have hl : ∀ p ∈ ps, 2*N*ps.length ≤ p+1 := by
    intro p hp
    exact Nat.le_of_not_gt (fun h => hn ⟨p,hp,h⟩)
  have hp := product_loss (2*N*ps.length) ps hl
  have scaled : ps.length*((2*N)*numerator ps) ≤
      ps.length*((2*N)*denominator ps + numerator ps) := by
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp
  have sm := Nat.le_of_mul_le_mul_left scaled hk
  have scaled' : (2*N*b)*numerator ps ≤ (2*(D*(b+1)) + b)*numerator ps := by
    calc
      _ = b*((2*N)*numerator ps) := by ac_rfl
      _ ≤ b*((2*N)*denominator ps + numerator ps) := Nat.mul_le_mul_left b sm
      _ = 2*(N*b*denominator ps) + b*numerator ps := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [← bal, Nat.add_mul]; ac_rfl
  have hineq := Nat.le_of_mul_le_mul_right scaled' (numerator_pos ps)
  have dn := numerator_parameter_gt D N b ps hD bal
  have lhs := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (show D+1 ≤ N by omega))
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hineq lhs
  omega

end ResidualEffectiveBound
