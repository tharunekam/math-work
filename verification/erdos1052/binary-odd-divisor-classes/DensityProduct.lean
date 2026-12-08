import Init

namespace BinaryCofactorDensity

private theorem pred_product_le (ps : List Nat) :
    (ps.map (fun p => p-1)).prod ≤ ps.prod := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.mul_le_mul (Nat.sub_le p 1) ih

/-- A finite product inequality for counting positive multiples. The
divisors may repeat and require only positivity. -/
theorem floor_product_bound (N : Nat) (ps : List Nat)
    (positive : ∀ p ∈ ps, 0 < p) :
    (N + (ps.map (fun p => N/p)).sum) * (ps.map (fun p => p-1)).prod ≤
      N * ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    let S := (ps.map (fun t => N/t)).sum
    let Q := (ps.map (fun t => t-1)).prod
    let R := ps.prod
    have hp : 0 < p := positive p List.mem_cons_self
    have main : (N+S)*Q ≤ N*R := ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))
    have one : N/p*(p-1) ≤ N :=
      Nat.le_trans (Nat.mul_le_mul_left (N/p) (Nat.sub_le p 1)) (Nat.div_mul_le_self N p)
    have term : (N/p*(p-1))*Q ≤ N*R := Nat.mul_le_mul one (pred_product_le ps)
    change (N+(N/p+S))*((p-1)*Q) ≤ N*(p*R)
    calc
      (N+(N/p+S))*((p-1)*Q) = (N+S)*Q*(p-1) + (N/p*(p-1))*Q := by
        rw [show N+(N/p+S) = (N+S)+(N/p) by omega, Nat.add_mul,
          Nat.mul_assoc (N+S) Q (p-1), Nat.mul_comm Q (p-1), Nat.mul_assoc (N/p) (p-1) Q]
      _ ≤ (N*R)*(p-1) + N*R := Nat.add_le_add (Nat.mul_le_mul_right (p-1) main) term
      _ = (N*R)*((p-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = N*(p*R) := by rw [Nat.sub_add_cancel hp, Nat.mul_assoc, Nat.mul_comm R p]

/-- Counting two residue classes in one period gives the precise
reciprocal-density increment when the new factors are adjoined. -/
theorem step_of_floor_cover {M phi : Nat} {ps : List Nat}
    (positive : ∀ p ∈ ps, 0 < p)
    (cover : 2*phi ≤ (ps.map (fun p => 8*M/p)).sum) :
    (4*M+phi)*(phi*(ps.map (fun p => p-1)).prod) ≤ 4*(M*ps.prod)*phi := by
  let Q := (ps.map (fun p => p-1)).prod
  let R := ps.prod
  have big : (8*M+2*phi)*Q ≤ 8*M*R := Nat.le_trans
    (Nat.mul_le_mul_right Q (Nat.add_le_add_left cover (8*M)))
    (floor_product_bound (8*M) ps positive)
  have small : (4*M+phi)*Q ≤ 4*M*R := by
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      2*((4*M+phi)*Q) = (8*M+2*phi)*Q := by
        rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
      _ ≤ 8*M*R := big
      _ = 2*(4*M*R) := by
        change (2*4)*M*R = 2*(4*M*R)
        simp only [Nat.mul_assoc]
  change (4*M+phi)*(phi*Q) ≤ 4*(M*R)*phi
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.mul_le_mul_right phi small

#print axioms floor_product_bound
#print axioms step_of_floor_cover

end BinaryCofactorDensity
