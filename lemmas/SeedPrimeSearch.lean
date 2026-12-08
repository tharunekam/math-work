import SeedDyadicSearch
import SeedDyadicWalk

/-! Finite search of even 53-adic exponents in the prime triple sector.
The two coefficients use dyadic and mod-three congruences together. -/
namespace SeedPrimeSearch

/-- Square modulo the modulus after every binary digit of the exponent. -/
private def power (a M : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % M
  | fuel+1, b =>
    if b = 0 then 1 % M else
      let x := power a M fuel (b/2)
      let square := x*x % M
      if b%2 = 0 then square else (square*a)%M

private theorem power_eq (a M fuel b : Nat) (bound : b < 2^fuel) :
    power a M fuel b = a^b % M := by
  induction fuel generalizing b with
  | zero =>
    have z : b = 0 := by simpa using bound
    simp [power, z]
  | succ fuel ih =>
    by_cases z : b=0
    · simp [power,z]
    · have half : b/2 < 2^fuel := by rw [Nat.pow_succ] at bound; omega
      simp only [power, if_neg z, ih (b/2) half]
      have pair : ((a^(b/2)%M)*(a^(b/2)%M))%M = a^(b/2+b/2)%M := by
        rw [← Nat.mul_mod, Nat.pow_add]
      rw [pair]
      by_cases parity : b%2=0
      · rw [if_pos parity, show b/2+b/2=b by omega]
      · rw [if_neg parity, Nat.mod_mul_mod, ← Nat.pow_succ, show (b/2+b/2).succ=b by omega]

/-- The available seventeen low bits cover every exponent at which the finite
envelope uses the sharp coefficient. -/
def inv (b : Nat) : Nat :=
  if b < 131072 then power 2314781 3145728 17 b else 2314781^b % 3145728

theorem inv_eq (b : Nat) : inv b = 2314781^b % 3145728 := by
  unfold inv; split
  next h => exact power_eq _ _ _ _ h
  next _ => rfl

def rowC (b : Nat) := max 1029 (inv b % 1572864)

def complementC (b : Nat) := max 1 (min (inv b) (3*inv b % 3145728))

def sharpBudget (r b : Nat) := (53*complementC b - 1)*(2*rowC b - 1)*2057^(r-1)

def lossSharp (r b : Nat) := Nat.log 53 (sharpBudget r b) - 1

theorem lossSharp_le (r b : Nat) :
    53^(lossSharp r b+1) ≤ (53*complementC b-1)*(2*rowC b-1)*2057^(r-1) := by
  change 53^(lossSharp r b+1) ≤ sharpBudget r b
  have hc : 1029 ≤ rowC b := Nat.le_max_left ..
  have hh : 1 ≤ complementC b := Nat.le_max_left ..
  have factor := Nat.mul_le_mul (show 52 ≤ 53*complementC b - 1 by omega)
      (show 2057 ≤ 2*rowC b - 1 by omega)
  have pw : 1 ≤ 2057^(r-1) := Nat.one_le_pow _ _ (by decide)
  have budget : 53 ≤ sharpBudget r b := by
    unfold sharpBudget
    have h := Nat.mul_le_mul factor pw
    omega
  have pos := Nat.log_pos (by decide : 1 < 53) budget
  unfold lossSharp
  rw [Nat.sub_add_cancel pos]
  exact Nat.pow_log_le_self _ (by omega)

private abbrev Fits (D0 t P r U b : Nat) :=
  b+lossSharp r b ≤ U ∧ 2*P*(2*rowC b-1)*2057^(t-1) ≤ 53^D0+1

private def chosen (D0 t P r U cap : Nat) : Nat :=
  2*(if 65536 < cap then cap/2 else
    SeedDyadicSearch.greatest (fun k => Fits D0 t P r U (2*k)) (cap/2))

private theorem dominated {D0 t P r U cap b : Nat} (even : b%2=0) (bound : b ≤ cap)
    (good : b ≤ 65536 → Fits D0 t P r U b) : b ≤ chosen D0 t P r U cap := by
  unfold chosen
  split
  next _ => omega
  next small =>
    have eqn : 2*(b/2) = b := by omega
    have fit : Fits D0 t P r U (2*(b/2)) := by rw [eqn]; exact good (by omega)
    have h := SeedDyadicSearch.greatest_dominates (fun k => Fits D0 t P r U (2*k))
        (Nat.div_le_div_right bound) fit
    omega

def advance (m D0 t P r U : Nat) : Nat :=
  U+chosen D0 t P r U (min (m/3) (U-SeedSuffixRecurrence.loss r))

theorem row_sound {m D0 t P r U b : Nat} (even : b%2=0) (cap : b ≤ m/3)
    (coarse : b+SeedSuffixRecurrence.loss r ≤ U)
    (sharp : b ≤ 65536 → b+lossSharp r b ≤ U)
    (product : b ≤ 65536 → 2*P*(2*rowC b-1)*2057^(t-1) ≤ 53^D0+1) :
    U+b ≤ advance m D0 t P r U :=
  Nat.add_le_add_left (dominated even (Nat.le_min.mpr ⟨cap, by omega⟩)
    (fun h => ⟨sharp h, product h⟩)) U

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- The largest final envelope is 786352. It occurs for seventeen positive rows. -/
theorem finite_maximum : ∀ i : Fin 19,
    let U := SeedDyadicWalk.iterate (advance 786432 44 i.val 786432000000002) i.val 44
    U ≤ 786352 ∧ (i.val = 17 → U = 786352) := by
  decide +kernel

/-- Every positive-row count affordable at deficit 44 falls short of the
triple exponent. -/
theorem finite_envelope (i : Fin 19) :
    SeedDyadicWalk.iterate (advance 786432 44 i.val 786432000000002) i.val 44 < 786432 :=
  Nat.lt_of_le_of_lt (finite_maximum i).1 (by decide)

end SeedPrimeSearch
