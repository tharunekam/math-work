import PhysicalMinorSound
import Mathlib.Tactic.NormNum

namespace Erdos132.DyadicPhysicalMinors
open Matrix Erdos132.PlanarGram Erdos132.PhysicalMinorCertificate

def indicator (b : Bool) : ℤ := if b then 1 else 0

/-- For a finite dyadic class choose its smallest exponent as the seed.
Every mark then has a nonnegative-integer exponent. The physical row table
after division by (h−1)x reduces to the literal zero/one adjacency matrix,
and its modular cofactor test vanishes for any five chosen rows and columns. -/
theorem test {ι : Type*} (A B : ι→Plane) (marked : ι→ι→Bool)
    (exponent : ι→ι→ℕ) {x h : ℝ} (xp : x≠0) (change_scale : h≠1)
    (palette : ∀i j, marked i j=true → sqDist (A i) (A j)=x*(4:ℝ)^exponent i j)
    (measured : ∀i j, sqDist (B i) (B j)=
      if marked i j then h*sqDist (A i) (A j) else sqDist (A i) (A j))
    (o : ι) (row col : Fin 5→ι) (tab : Nat→Nat→Int)
    (integer_table : ∀i j : Fin 5, tab i.val j.val=
      indicator (marked (row i) o)+indicator (marked (col j) o)-indicator (marked (row i) (col j))) :
    det5 tab%3=0 := by
  let D := fun i j => if marked i j then (4:ℤ)^exponent i j else 0
  have reduced (i j : ι) : (D i j : ZMod 3)=(indicator (marked i j) : ZMod 3) := by
    cases hm : marked i j with
    | false => simp [D,indicator,hm]
    | true =>
      have four : (4:ZMod 3)=1 := by decide
      simp [D,indicator,hm,Int.cast_pow,four]
  have factor (i j : ι) :
      (h-1)*x*(D i j:ℝ)=sqDist (B i) (B j)-sqDist (A i) (A j) := by
    cases hm : marked i j with
    | false => simp [D,hm,measured]
    | true =>
      have move := measured i j
      rw [if_pos hm] at move
      have square := palette i j hm
      simp only [D,hm,if_true,Int.cast_pow,Int.cast_ofNat]
      rw [move,square]
      ring
  apply PhysicalMinorSound.physical (Int.castRingHom ℝ) (by
      intro a b eq
      exact_mod_cast (show (a:ℝ)=(b:ℝ) from eq))
    (Int.castRingHom (ZMod 3)) A B D (mul_ne_zero (sub_ne_zero.mpr change_scale) xp)
    factor o row col tab
  intro i j
  rw [integer_table]
  change ((indicator (marked (row i) o)+indicator (marked (col j) o)-
      indicator (marked (row i) (col j)) : ℤ):ZMod 3)=
    ((D (row i) o+D (col j) o-D (row i) (col j):ℤ):ZMod 3)
  simp only [Int.cast_add,Int.cast_sub,reduced]

end Erdos132.DyadicPhysicalMinors
#print axioms Erdos132.DyadicPhysicalMinors.test
