import PrimePathBarrier
import PrimePathWordUnique

/-! The explicit binary supplier path for X = 2^L and odd exponent 2n+3.
The construction and its endpoint require no primality hypotheses. -/
namespace PrimePathCanonicalWord

open BranchPathGain BranchMultiplierInterval PrimePathWordUnique

def minimal : Step := ⟨0, 0⟩

def large (L : Nat) : Step := ⟨L, 0⟩

def initial (L : Nat) : List Step := List.replicate (L - 1) minimal

def block (L : Nat) : List Step := large L :: initial L

/-- Start with L−1 minimal edges. Each new exponent pair appends one edge
of factor 2^(L+1) followed by L−1 minimal edges. -/
def canonical (L : Nat) : Nat → List Step
  | 0 => initial L
  | n + 1 => canonical L n ++ block L

private theorem factor_large (L : Nat) : factor (large L) = 2 ^ (L+1) := by
  simp [large, factor, multiplier]

private theorem initial_factors {L : Nat} {s : Step} (hs : s ∈ initial L) :
    factor s = 2 := by
  have eqn := (List.mem_replicate.mp hs).2
  rw [eqn]
  rfl

theorem canonical_powerWord (L n : Nat) : PowerWord (canonical L n) := by
  induction n with
  | zero => exact fun _ hs => ⟨1, initial_factors hs⟩
  | succ n ih =>
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact ih s h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨L+1, factor_large L⟩
      · exact ⟨1, initial_factors h⟩

private theorem endpoint_append (v : Nat) (xs ys : List Step) :
    endpoint v (xs ++ ys) = endpoint (endpoint v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons s ss ih => exact ih (next s v)

private theorem total_append (xs ys : List Step) :
    total (xs ++ ys) = total xs * total ys := by
  induction xs with
  | nil => simp [total]
  | cons s ss ih =>
    simp only [List.cons_append, total, ih]
    ac_rfl

private theorem initial_endpoint (L v : Nat) (hv : 1 < v) :
    endpoint v (initial L) = 2 ^ (L-1) * (v-1) + 1 := by
  rw [PrimePathBarrier.endpoint_of_factors_two _ hv (fun _ h => initial_factors h)]
  simp [initial]

private theorem half_scale {L : Nat} (hL : 0 < L) : 2 ^ (L-1) * 2 = 2 ^ L := by
  rw [← Nat.pow_succ]
  exact congrArg (fun e => 2^e) (by omega)

private theorem block_recurrence {L v : Nat} (hL : 0 < L) (hv : 1 < v) :
    endpoint v (block L) + 2^L = 2^L * 2^L * v + 1 := by
  let X := 2^L
  have hX : 0 < X := Nat.two_pow_pos L
  have hXv : 1 < X*v := by
    have low := Nat.mul_le_mul_right v hX
    change 1*v ≤ X*v at low
    rw [Nat.one_mul] at low
    exact Nat.lt_of_lt_of_le hv low
  have first : next (large L) v = 2*(X*v)-1 := by
    change factor (large L)*v-1 = _
    rw [factor_large, Nat.pow_succ]
    dsimp only [X]
    congr 1
    ac_rfl
  change endpoint (next (large L) v) (initial L) + X = X*X*v+1
  rw [first, initial_endpoint _ _ (by omega)]
  rw [show 2*(X*v)-1-1 = 2*(X*v-1) by omega, ← Nat.mul_assoc, half_scale hL]
  change X*(X*v-1)+1+X = X*X*v+1
  calc
    _ = X*((X*v-1)+1)+1 := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ = _ := by rw [show X*v-1+1 = X*v by omega, Nat.mul_assoc]

private theorem preserves_gt_one (v : Nat) (ss : List Step) (hv : 1 < v) :
    1 < endpoint v ss := by
  have low := suffix_doubling_lower ss v
  have h := Nat.mul_le_mul_right (v-1) (Nat.two_pow_pos ss.length)
  simp only [Nat.one_mul] at h
  omega

private theorem base_identity (X : Nat) (hX : 0 < X) :
    (X+1)*(X*(X-1)+1) = X^3+1 := by
  cases X with
  | zero => omega
  | succ x =>
    simp only [Nat.succ_sub_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind

/-- Multiplication by X+1 gives X^(2n+3)+1 at the terminal vertex. -/
theorem canonical_endpoint {L : Nat} (hL : 0 < L) (n : Nat) :
    (2^L+1)*endpoint (2*2^L-1) (canonical L n) = (2^L)^(2*n+3)+1 := by
  let X := 2^L
  have hX : 1 < X := Nat.lt_of_lt_of_le (by decide : 1 < 2)
    (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hL)
  have hp : 1 < 2*X-1 := by omega
  change (X+1)*endpoint (2*X-1) (canonical L n) = X^(2*n+3)+1
  induction n with
  | zero =>
    change (X+1)*endpoint (2*X-1) (initial L) = X^3+1
    rw [initial_endpoint _ _ hp, show 2*X-1-1 = 2*(X-1) by omega,
      ← Nat.mul_assoc, half_scale hL]
    exact base_identity X (by omega)
  | succ n ih =>
    let v := endpoint (2*X-1) (canonical L n)
    have hv := preserves_gt_one _ (canonical L n) hp
    have recn : endpoint v (block L)+X = X*X*v+1 := block_recurrence hL hv
    change (X+1)*v = X^(2*n+3)+1 at ih
    rw [canonical, endpoint_append]
    change (X+1)*endpoint v (block L) = X^(2*(n+1)+3)+1
    apply Nat.add_right_cancel (m := (X+1)*X)
    rw [← Nat.mul_add, recn, Nat.mul_add, Nat.mul_one]
    calc
      _ = X*X*((X+1)*v)+(X+1) := by ac_rfl
      _ = X*X*(X^(2*n+3)+1)+(X+1) := by rw [ih]
      _ = _ := by
        rw [show 2*(n+1)+3 = (2*n+3)+2 by omega, Nat.pow_add X (2*n+3) 2, Nat.pow_two]
        grind

private theorem total_minimal (k : Nat) : total (List.replicate k minimal) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, total, ih, Nat.pow_succ]
    rfl

/-- The product of the explicit path's full edge factors is X^(2n+1)/2. -/
theorem canonical_total {L : Nat} (hL : 0 < L) (n : Nat) :
    2*total (canonical L n) = (2^L)^(2*n+1) := by
  let X := 2^L
  have hhalf : 2*total (initial L) = X := by
    change 2*total (List.replicate (L-1) minimal) = 2^L
    rw [total_minimal, Nat.mul_comm, half_scale hL]
  have hblock : total (block L) = X*X := by
    change total (initial L)*factor (large L) = X*X
    rw [factor_large, Nat.pow_succ]
    calc
      _ = 2*total (initial L)*X := by dsimp only [X]; ac_rfl
      _ = _ := by rw [hhalf]
  change 2*total (canonical L n) = X^(2*n+1)
  induction n with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add, Nat.pow_one, canonical] using hhalf
  | succ n ih =>
    rw [canonical, total_append, ← Nat.mul_assoc, ih, hblock,
      show 2*(n+1)+1 = (2*n+1)+2 by omega, Nat.pow_add X (2*n+1) 2, Nat.pow_two]

end PrimePathCanonicalWord
