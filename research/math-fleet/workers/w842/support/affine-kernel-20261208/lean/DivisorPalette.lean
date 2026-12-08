import Init

/-! Arithmetic part of the finite-plane construction for Erickson's exact-coloring
problem. The anchor construction comes from the W842 affine-direction argument,
building on Stacey–Weidl and Ranđelović. The finite-plane incidence assertion enters
as the saturation hypothesis. The CRT search supplies the interval witnesses. -/
namespace Erickson.AffineDivisor

/-- The palette of an infinite set with x and y anchors and z direction colors
consists of its baseline color, the xy distinct cross colors and those z colors. -/
theorem avoids_palette {a b q L r m : Nat}
    (target : m = 1 + L + r) (cut : a * q < L)
    (factor : ∀ x, x ≤ a → x ∣ L → x * b < L)
    {x y z : Nat} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ r)
    (saturates : q < y → z = r) : 1 + x * y + z ≠ m := by
  intro bad
  have lower : L ≤ x * y := by omega
  have many : q < y := by
    apply Nat.lt_of_not_ge
    intro small
    have h := Nat.mul_le_mul hx small
    omega
  have same := saturates many
  have product : x * y = L := by omega
  have divides : x ∣ L := ⟨y, product.symm⟩
  have bound := factor x hx divides
  have upper := Nat.mul_le_mul_left x hy
  omega

/-- A strict integer cap suffices for every possible first-class divisor. -/
theorem factor_of_cap {a b L g d : Nat} (anchor : a * b = L + g)
    (cap : d * (L + g) < a * L)
    (maximum : ∀ x, x ≤ a → x ∣ L → x ≤ d) :
    ∀ x, x ≤ a → x ∣ L → x * b < L := by
  have scaled : a * (d * b) < a * L := by
    calc
      a * (d * b) = d * (a * b) := Nat.mul_left_comm a d b
      _ = d * (L + g) := by rw [anchor]
      _ < a * L := cap
  have strict : d * b < L := by
    apply Nat.lt_of_not_ge
    intro h
    exact (Nat.not_le_of_lt scaled) (Nat.mul_le_mul_left a h)
  intro x hx hdiv
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (maximum x hx hdiv)) strict

/-- The sieve rejects every divisor from four through a. Its remaining upper
bound on the possible selected anchor count is exactly the numerical program's. -/
def smallDivisor (L : Nat) : Nat := if 3 ∣ L then 3 else if 2 ∣ L then 2 else 1

theorem smallDivisor_bound {L a : Nat}
    (sieved : ∀ x, 4 ≤ x → x ≤ a → ¬ x ∣ L) :
    ∀ x, x ≤ a → x ∣ L → x ≤ smallDivisor L := by
  intro x hx hdiv
  have hsmall : x ≤ 3 := by
    apply Nat.le_of_not_gt
    intro hfour
    exact sieved x hfour hx hdiv
  unfold smallDivisor
  split
  · exact hsmall
  · rename_i hthree
    have ne3 : x ≠ 3 := fun e => hthree (e ▸ hdiv)
    split
    · omega
    · rename_i htwo
      have ne2 : x ≠ 2 := fun e => htwo (e ▸ hdiv)
      omega

/-- Every infinite-subset palette described by an accepted divisor witness avoids
the target m. The full coloring has exactly c colors by the same integer identity. -/
theorem witness {a b q L r m c g : Nat}
    (target : m = 1 + L + r) (gap : c = m + g)
    (anchor : a * b = L + g) (cut : a * q < L)
    (sieved : ∀ x, 4 ≤ x → x ≤ a → ¬ x ∣ L)
    (cap : smallDivisor L * (L + g) < a * L) :
    c = 1 + a * b + r ∧
    ∀ x y z, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1 + x * y + z ≠ m := by
  constructor
  · omega
  · intro x y z hx hy hz hsat
    exact avoids_palette target cut (factor_of_cap anchor cap (smallDivisor_bound sieved)) hx hy hz hsat

end Erickson.AffineDivisor

#print axioms Erickson.AffineDivisor.avoids_palette
#print axioms Erickson.AffineDivisor.factor_of_cap
#print axioms Erickson.AffineDivisor.smallDivisor_bound
#print axioms Erickson.AffineDivisor.witness
