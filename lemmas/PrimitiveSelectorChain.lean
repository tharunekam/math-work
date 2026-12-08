import Init

namespace Sun.PrimitiveSelector

private theorem square_mod_nine (x : Nat) :
    x ^ 2 % 9 = 0 ∨ x ^ 2 % 9 = 1 ∨ x ^ 2 % 9 = 4 ∨ x ^ 2 % 9 = 7 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%9=0 ∨ x%9=1 ∨ x%9=2 ∨ x%9=3 ∨ x%9=4 ∨ x%9=5 ∨
      x%9=6 ∨ x%9=7 ∨ x%9=8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]

private theorem square_mod_eight (x : Nat) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨
      x%8=6 ∨ x%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h]

private theorem pow25_mod_nine (d : Nat) :
    25 ^ d % 9 = (if d % 3 = 0 then 1 else if d % 3 = 1 then 7 else 4) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have h : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases h with h|h|h <;> simp [Nat.add_mod d 1 3, h]

/-- The modulus-nine seed of each chain. The two shifts are 3 and 2. -/
theorem channel_seed {R d u v : Nat} (hR : R % 9 = 1) :
    (R = 25^d + u^2 + v^2 → 3 ∣ d+3) ∧
    (R = 4*25^d + u^2 + v^2 → 3 ∣ d+2) := by
  have hp := pow25_mod_nine d
  have h : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  constructor <;> intro hr <;> rw [Nat.dvd_iff_mod_eq_zero]
  all_goals
    rcases square_mod_nine u with hu|hu|hu|hu <;>
      rcases square_mod_nine v with hv|hv|hv|hv <;>
      rcases h with hd|hd|hd <;> simp [hd] at hp <;> omega

/-- An edge records the local restriction for this particular exponent. -/
def edgesForce (p : Nat) (rest : List Nat) (m : Nat) : Prop :=
  match rest with
  | [] => True
  | q :: qs => (p ∣ m → q ∣ m) ∧ edgesForce q qs m

def chainLcm (p : Nat) (rest : List Nat) : Nat :=
  match rest with
  | [] => p
  | q :: qs => p.lcm (chainLcm q qs)

theorem chainLcm_dvd (p m : Nat) (rest : List Nat)
    (start : p ∣ m) (edges : edgesForce p rest m) : chainLcm p rest ∣ m := by
  induction rest generalizing p with
  | nil => exact start
  | cons q qs ih => exact Nat.lcm_dvd start (ih q (edges.1 start) edges.2)

/-- A finite pair of certified chains excludes the entire first-root-one branch. -/
theorem excludes_first_root_one {R B : Nat} {evenChain oddChain : List Nat}
    (h8 : R % 8 = 6) (h9 : R % 9 = 1) (size : R < 25^B)
    (hEven : B+3 ≤ chainLcm 3 evenChain) (hOdd : B+2 ≤ chainLcm 3 oddChain)
    (forceEven : ∀ d u v, R = 25^d + u^2 + v^2 → edgesForce 3 evenChain (d+3))
    (forceOdd : ∀ d u v, R = 4*25^d + u^2 + v^2 → edgesForce 3 oddChain (d+2)) :
    ∀ c d u v : Nat, R ≠ 4^c*25^d + u^2 + v^2 := by
  intro c d u v hr
  have powPos : 0 < 4^c := Nat.pow_pos (by decide)
  have lower : 25^d ≤ 4^c*25^d := by
    simpa using Nat.mul_le_mul_right (25^d) powPos
  have hd : d < B := by
    apply Nat.lt_of_not_ge
    intro h
    have hp := Nat.pow_le_pow_right (n := 25) (by decide) h
    omega
  rcases c with _|c
  · simp at hr
    have seed := (channel_seed (d:=d) (u:=u) (v:=v) h9).1 hr
    have div := chainLcm_dvd 3 (d+3) evenChain seed (forceEven d u v hr)
    have bound := Nat.le_of_dvd (by omega : 0 < d+3) div
    omega
  rcases c with _|c
  · simp at hr
    have seed := (channel_seed (d:=d) (u:=u) (v:=v) h9).2 hr
    have div := chainLcm_dvd 3 (d+2) oddChain seed (forceOdd d u v hr)
    have bound := Nat.le_of_dvd (by omega : 0 < d+2) div
    omega
  · have off : (4^(c+2)*25^d)%8 = 0 := by
      rw [Nat.pow_add, Nat.mul_mod _ (25^d), Nat.mul_mod (4^c) (4^2)]
      simp
    change R = 4^(c+2)*25^d + u^2 + v^2 at hr
    have em := congrArg (fun z : Nat => z % 8) hr
    change R % 8 = (4^(c+2)*25^d + u^2 + v^2) % 8 at em
    rw [h8, Nat.add_mod _ (v^2), Nat.add_mod _ (u^2), off] at em
    rcases square_mod_eight u with hu|hu|hu <;>
      rcases square_mod_eight v with hv|hv|hv <;> simp [hu, hv] at em

#print axioms channel_seed
#print axioms chainLcm_dvd
#print axioms excludes_first_root_one
end Sun.PrimitiveSelector
