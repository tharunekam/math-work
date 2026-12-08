import Init

/-! Cleared-denominator Euler-product bounds for the repeated-41 branch. -/
namespace Force8191Euler

def eulerNum (xs : List Nat) := (xs.map (fun p => p+1)).prod

def mass (cost : Nat → Nat) (xs : List Nat) := (xs.map cost).sum

/-- A union bound on the Euler factors. Each integer cost covers L/p.
It need not divide L; the statement also allows the total cost to exceed L. -/
theorem product_bound (xs : List Nat) (L : Nat) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p) :
    (L-mass cost xs)*eulerNum xs ≤ L*xs.prod := by
  induction xs with
  | nil => simp [mass,eulerNum]
  | cons p ps ih =>
    have hp := cover p (by simp)
    have tail := ih (fun x hx => cover x (by simp [hx]))
    let x := L-(cost p+mass cost ps)
    have step : x*(p+1) ≤ (L-mass cost ps)*p := by
      by_cases h : cost p+mass cost ps ≤ L
      · have eq : L-mass cost ps = x+cost p := by dsimp [x]; omega
        rw [eq,Nat.add_mul,Nat.mul_add_one,Nat.mul_comm (cost p)]
        have hx : x ≤ L := Nat.sub_le .. 
        omega
      · have z : x=0 := by dsimp [x]; omega
        simp [z]
    change x*((p+1)*eulerNum ps) ≤ L*(p*ps.prod)
    calc
      _ = (x*(p+1))*eulerNum ps := by ac_rfl
      _ ≤ ((L-mass cost ps)*p)*eulerNum ps := Nat.mul_le_mul_right _ step
      _ = p*((L-mass cost ps)*eulerNum ps) := by ac_rfl
      _ ≤ p*(L*ps.prod) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl

/-- If residual reciprocal mass is at most 175 per million, then the
residual Euler product is bounded by 1,000,000 / 999,825. -/
theorem residual_bound (xs : List Nat) {L : Nat} (hL : 0<L) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p)
    (small : 1000000*mass cost xs ≤ 175*L) :
    999825*eulerNum xs ≤ 1000000*xs.prod := by
  have b := product_bound xs L cost cover
  have le : 999825*L ≤ 1000000*(L-mass cost xs) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
  calc
    _ = (999825*L)*eulerNum xs := by ac_rfl
    _ ≤ (1000000*(L-mass cost xs))*eulerNum xs := Nat.mul_le_mul_right _ le
    _ ≤ 1000000*(L*xs.prod) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

def core : List Nat := [3,5,7,13,127,163,1303,3301,3361]

private theorem prefactor {u v : Nat} (hu : 2^32 ≤ u) (hv : 41^4 ≤ v) :
    1000000*(u+1)*(v+1)*eulerNum core < 999825*(2*u*v)*core.prod := by
  let U := 2^32
  let V := 41^4
  have bu : (u+1)*U ≤ (U+1)*u := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm u]; omega
  have bv : (v+1)*V ≤ (V+1)*v := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm v]; omega
  have num : 1000000*(U+1)*(V+1)*eulerNum core < 999825*(2*U*V)*core.prod := by decide +kernel
  have pu : 0<u := by omega
  have pv : 0<v := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=U*V)
  calc
    _ = (1000000*eulerNum core)*(((u+1)*U)*((v+1)*V)) := by ac_rfl
    _ ≤ (1000000*eulerNum core)*(((U+1)*u)*((V+1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bu bv)
    _ = (1000000*(U+1)*(V+1)*eulerNum core)*(u*v) := by ac_rfl
    _ < (999825*(2*U*V)*core.prod)*(u*v) := Nat.mul_lt_mul_of_pos_right num (Nat.mul_pos pu pv)
    _ = _ := by ac_rfl

/-- The exact unitary-perfect product contradicts the residual bound. -/
theorem impossible {u v : Nat} (hu : 2^32 ≤ u) (hv : 41^4 ≤ v)
    (xs : List Nat) (positive : 0 < xs.prod)
    (cap : 999825 * eulerNum xs ≤ 1000000*xs.prod)
    (balance : (u+1)*(v+1)*eulerNum core*eulerNum xs = 2*u*v*core.prod*xs.prod) : False := by
  have total := Nat.mul_lt_mul_of_pos_right (prefactor hu hv) positive
  have contradiction : 999825*(2*u*v*core.prod*xs.prod) < 999825*(2*u*v*core.prod*xs.prod) := by
    calc
      _ = ((u+1)*(v+1)*eulerNum core)*(999825*eulerNum xs) := by rw [← balance]; ac_rfl
      _ ≤ ((u+1)*(v+1)*eulerNum core)*(1000000*xs.prod) := Nat.mul_le_mul_left _ cap
      _ = (1000000*(u+1)*(v+1)*eulerNum core)*xs.prod := by ac_rfl
      _ < (999825*(2*u*v)*core.prod)*xs.prod := total
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ contradiction

end Force8191Euler
