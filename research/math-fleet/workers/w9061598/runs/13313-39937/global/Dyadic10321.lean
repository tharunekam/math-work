prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas

/-! Repeated-squaring certificates for the sixth repeated prime 10321. -/
namespace E1052RankSix10321

def squareResidue (a m : Nat) : Nat → Nat
  | 0 => a%m
  | t+1 => let x := squareResidue a m t; (x*x)%m

theorem squareResidue_eq (a m t : Nat) : squareResidue a m t = a^(2^t)%m := by
  induction t with
  | zero => simp [squareResidue]
  | succ t ih =>
    simp only [squareResidue,ih,Nat.pow_succ 2 t,Nat.pow_mul,Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

def layers : List (Nat × Nat) := [(0, 13), (1, 53261521), (2, 17), (3, 577), (4, 799489), (5, 769), (6, 18433), (7, 257), (8, 19457), (12, 1146881), (14, 65537), (15, 80084993), (16, 2752513), (18, 5767169)]

def boundedPrimeCheck (bound p : Nat) : Bool :=
  decide (p < (bound+1)^2) &&
    (List.range (bound+1)).all (fun d => decide (d<2 ∨ p%d ≠ 0))

def primeData : List (Nat × Nat) :=
  [(2, 5), (3, 13), (4, 17), (4, 19), (16, 257), (21, 457), (24, 577), (27, 769), (135, 18433), (139, 19457), (256, 65537), (894, 799489), (1070, 1146881), (1173, 1376257), (1659, 2752513), (2401, 5767169), (7298, 53261521), (8949, 80084993)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked_layers : layers.all (fun r => squareResidue 10321 r.2 r.1 == r.2-1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked_trial_ranges : primeData.all (fun r => boundedPrimeCheck r.1 r.2) = true := by
  decide +kernel

theorem successor_witnesses :
    (53261521+1)%457=0 ∧ (799489+1)%5=0 ∧ (18433+1)%13=0 ∧
    (2752513+1)%1376257=0 ∧ (1376257+1)%13=0 ∧
    squareResidue 2 80084993 8 ^ 13 % 80084993 = 7529003 := by decide +kernel

/-- Each excluded layer rules out its corresponding equality for the exponent.
The first nine force divisibility by 512. -/
theorem bootstrap {e : Nat}
    (h0 : e % 2 ≠ 1)
    (h1 : e % 4 ≠ 2)
    (h2 : e % 8 ≠ 4)
    (h3 : e % 16 ≠ 8)
    (h4 : e % 32 ≠ 16)
    (h5 : e % 64 ≠ 32)
    (h6 : e % 128 ≠ 64)
    (h7 : e % 256 ≠ 128)
    (h8 : e % 512 ≠ 256) :
    512 ∣ e := by omega

#print axioms squareResidue_eq
#print axioms checked_layers
#print axioms checked_trial_ranges
#print axioms successor_witnesses
#print axioms bootstrap
end E1052RankSix10321
