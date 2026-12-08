import Init

/-! Arithmetic of the level-24 seeds for the exponent of 53. -/
namespace Level24SeedArithmetic

/-- The residue after `k` successive squarings. -/
def squareResidue (b m : Nat) : Nat → Nat
  | 0 => b % m
  | k + 1 =>
    let r := squareResidue b m k
    r * r % m

theorem squareResidue_eq (b m k : Nat) : squareResidue b m k = b ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [squareResidue]
  | succ k ih =>
    change squareResidue b m k * squareResidue b m k % m = _
    rw [ih, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ m).symm

/-- Each pair consists of an odd cofactor and its seed modulus. -/
def seeds : List (Nat × Nat) :=
  [(29, 725138119065601), (67, 616507088306177), (79, 69215042142209),
   (89, 459135527157761), (103, 1313517466550273), (127, 276991836161),
   (131, 23406732902401), (133, 11674526416897), (139, 401109680129),
   (149, 5524569456641), (167, 459494391809), (179, 1483542102017),
   (199, 105301525135361), (203, 6811549697), (229, 315042562049)]

private def seedResidue (d q : Nat) := (squareResidue 53 q 24) ^ d % q

private theorem powerResidue_eq (b k d q : Nat) :
    (squareResidue b q k) ^ d % q = b ^ (2 ^ k * d) % q := by
  calc
    _ = (b ^ (2 ^ k) % q) ^ d % q :=
      congrArg (fun x => x ^ d % q) (squareResidue_eq b q k)
    _ = (b ^ (2 ^ k)) ^ d % q := (Nat.pow_mod (b ^ (2 ^ k)) d q).symm
    _ = _ := congrArg (fun x => x % q) (Nat.pow_mul b (2 ^ k) d).symm

private theorem seedResidue_eq (d q : Nat) :
    seedResidue d q = 53 ^ (2 ^ 24 * d) % q :=
  powerResidue_eq 53 24 d q

private def checkSeed (p : Nat × Nat) : Bool := seedResidue p.1 p.2 + 1 == p.2

private theorem checkSeeds : seeds.all checkSeed = true := by decide

/-- The ordinary residue is exactly one less than the modulus for every seed. -/
theorem seed_residue_succ_eq {d q : Nat} (mem : (d, q) ∈ seeds) :
    53 ^ (2 ^ 24 * d) % q + 1 = q := by
  have check := List.all_eq_true.mp checkSeeds (d, q) mem
  have residue : seedResidue d q + 1 = q := beq_iff_eq.mp check
  exact (congrArg (fun x => x + 1) (seedResidue_eq d q).symm).trans residue

/-- The seed divides the numerator forced at level 24 and odd cofactor `d`. -/
theorem seed_dvd {d q : Nat} (mem : (d, q) ∈ seeds) :
    q ∣ 53 ^ (2 ^ 24 * d) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc
    _ = (53 ^ (2 ^ 24 * d) % q + 1) % q := (Nat.mod_add_mod _ q 1).symm
    _ = q % q := congrArg (fun x => x % q) (seed_residue_succ_eq mem)
    _ = 0 := Nat.mod_self _

end Level24SeedArithmetic
