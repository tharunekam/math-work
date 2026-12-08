prelude
import Init.Data.AC
import Init.Omega
import Init.TacticsExtra
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Fin.Lemmas
import Init.Data.Int.Pow

/-! Distinct translated binary norms in a prescribed pair of residue classes.
The long coordinate runs just above the square root of X. The square of the
short coordinate is smaller than the gap between successive long squares. -/
namespace SunDyadicCoordinates

def xCount (X G : Nat) := X.sqrt / (8*G)
def yCount (X G : Nat) := X.sqrt.sqrt / G

private theorem square_succ (n : Nat) : (n+1)^2 = n^2 + 2*n + 1 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem square_strict {a b : Nat} (h : a < b) : a^2 < b^2 := by
  have hh := Nat.pow_le_pow_left (show a+1 ≤ b by omega) 2
  rw [square_succ] at hh
  omega

private theorem square_root_bounds (X : Nat) : X.sqrt^2 ≤ X ∧ X < (X.sqrt+1)^2 := by
  simpa only [Nat.pow_two] using And.intro (Nat.sqrt_le X) (Nat.lt_succ_sqrt X)

private def longCoord (L G r i : Nat) := (L/G+1+i)*G + r%G
private def shortCoord (G r j : Nat) := j*G + r%G

private theorem long_limits {L G r i : Nat} (hG : 0<G) (hi : i<L/(8*G)) :
    L < longCoord L G r i ∧ 4*longCoord L G r i ≤ 5*L := by
  let A := L/(8*G)
  have aw : 8*(A*G) ≤ L := by
    have h := Nat.div_mul_le_self L (8*G)
    change A*(8*G) ≤ L at h
    simpa only [← Nat.mul_assoc, Nat.mul_comm A 8] using h
  have h₁ := Nat.mod_lt L hG
  have h₂ := Nat.mod_lt r hG
  have eqn := Nat.div_add_mod L G
  rw [Nat.mul_comm G (L/G)] at eqn
  have h₃ := Nat.mul_le_mul_right G (show i+2 ≤ 2*A by change i<A at hi; omega)
  simp only [Nat.add_mul, Nat.mul_assoc] at h₃
  simp only [longCoord, Nat.add_mul, Nat.one_mul]
  omega

private theorem short_limit {L G r j : Nat} (hG : 0<G) (hj : j<L.sqrt/G) :
    (shortCoord G r j)^2 ≤ L := by
  have bw := Nat.div_mul_le_self L.sqrt G
  have h := Nat.mul_le_mul_right G (show j+1 ≤ L.sqrt/G from hj)
  rw [Nat.add_mul, Nat.one_mul] at h
  have h₁ := Nat.mod_lt r hG
  have small : shortCoord G r j ≤ L.sqrt := by unfold shortCoord; omega
  exact Nat.le_trans (Nat.pow_le_pow_left small 2) (square_root_bounds L).1

private theorem in_interval {T X x y : Nat} (large : 8*(T+2) ≤ X)
    (xl : X.sqrt < x) (xu : 4*x ≤ 5*X.sqrt) (ys : y^2 ≤ X.sqrt) :
    X < T+x^2+y^2 ∧ T+x^2+y^2 < 2*X := by
  let L := X.sqrt
  have sq := square_root_bounds X
  change L^2 ≤ X ∧ X < (L+1)^2 at sq
  have l4 : 4 ≤ L := by
    apply Nat.le_of_not_lt
    intro small
    have hb := Nat.pow_le_pow_left (show L+1 ≤ 4 by omega) 2
    omega
  have four : 4*L ≤ X := Nat.le_trans (Nat.mul_le_mul_right L l4)
    (by simpa only [Nat.pow_two] using sq.1)
  have lower := Nat.pow_le_pow_left (show L+1 ≤ x from xl) 2
  have upper := Nat.pow_le_pow_left xu 2
  rw [Nat.mul_pow, Nat.mul_pow] at upper
  change 16*x^2 ≤ 25*L^2 at upper
  change y^2 ≤ L at ys
  omega

private theorem disjoint_rows {T x z y w L : Nat} (lt : x < z) (lower : L < x)
    (small : y^2 ≤ L) : T+x^2+y^2 < T+z^2+w^2 := by
  have step := Nat.pow_le_pow_left (show x+1 ≤ z from lt) 2
  rw [square_succ] at step
  omega

private theorem residue (n r G : Nat) : (n*G + r%G)%G = r%G := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]

/-- An injection indexed by two intervals. Each value has coordinates in
the prescribed residue classes, including when either class is zero. -/
theorem dyadic_grid (T X G x0 y0 : Nat) (hG : 0 < G) (large : 8*(T+2) ≤ X) :
    ∃ v : (Fin (xCount X G) × Fin (yCount X G)) → Nat,
      (∀ i j, v i = v j → i = j) ∧ ∀ i, X < v i ∧ v i < 2*X ∧
      ∃ x y : Nat, x%G=x0%G ∧ y%G=y0%G ∧ v i=T+x^2+y^2 := by
  let L := X.sqrt
  let A := xCount X G
  let B := yCount X G
  let x : Fin A → Nat := fun i => longCoord L G x0 i.val
  let y : Fin B → Nat := fun j => shortCoord G y0 j.val
  let v : (Fin A × Fin B) → Nat := fun z => T+(x z.1)^2+(y z.2)^2
  have xinc {i k : Fin A} (h : i.val < k.val) : x i < x k := by
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h _) hG) _
  have yinc {j k : Fin B} (h : j.val < k.val) : y j < y k :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h hG) _
  have rowLt (i k : Fin A) (j l : Fin B) (h : i.val < k.val) : v (i,j) < v (k,l) := by
    exact disjoint_rows (xinc h) (long_limits hG i.isLt).1 (short_limit hG j.isLt)
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ he
    have same : i = k := by
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val k.val with h | eq | h
      · exact False.elim ((Nat.ne_of_lt (rowLt i k j l h)) he)
      · exact eq
      · exact False.elim ((Nat.ne_of_lt (rowLt k i l j h)) he.symm)
    subst k
    have sqEq : (y j)^2 = (y l)^2 := Nat.add_left_cancel he
    have hsecond : j = l := by
      apply Fin.ext
      rcases Nat.lt_trichotomy j.val l.val with h | eq | h
      · exact False.elim ((Nat.ne_of_lt (square_strict (yinc h))) sqEq)
      · exact eq
      · exact False.elim ((Nat.ne_of_lt (square_strict (yinc h))) sqEq.symm)
    subst l
    rfl
  · rintro ⟨i,j⟩
    have hx := long_limits (L:=L) (r:=x0) hG i.isLt
    have hy := short_limit (L:=L) (r:=y0) hG j.isLt
    have bounds := in_interval large hx.1 hx.2 hy
    exact ⟨bounds.1, bounds.2, x i, y j, residue .., residue .., rfl⟩

private theorem quotient_bound {n m : Nat} (hm : 0 < m) (fit : m ≤ n) :
    n ≤ 2*(m*(n/m)) := by
  have whole : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using fit)
  have first : m ≤ m*(n/m) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m whole
  have div := Nat.div_add_mod n m
  have remn := Nat.mod_lt n hm
  omega

private theorem root_majorant {n : Nat} (pos : 0 < n.sqrt) : n ≤ 4*n.sqrt^2 := by
  have upper := (square_root_bounds n).2
  have h := Nat.pow_le_pow_left (show n.sqrt+1 ≤ 2*n.sqrt by omega) 2
  rw [Nat.mul_pow] at h
  omega

/-- This integer bound exhibits the three-quarter exponent with the two
losses of G from prescribing the coordinate classes. -/
theorem grid_card_power (X G : Nat) (hG : 0 < G) (hX : 16 ≤ X)
    (hS : 8*G ≤ X.sqrt) (hR : G ≤ X.sqrt.sqrt) :
    X^3 ≤ (256*G^2*(xCount X G*yCount X G))^4 := by
  let L := X.sqrt
  let S := L.sqrt
  have lpos : 0 < X.sqrt := by
    have bound := (square_root_bounds X).2
    by_cases hz : X.sqrt = 0
    · rw [hz] at bound; omega
    · omega
  have xl : X ≤ 4*L^2 := root_majorant lpos
  have ls : L ≤ 4*S^2 := root_majorant (by change 0 < X.sqrt.sqrt; omega)
  have xs : X ≤ 64*S^4 := by
    have b := Nat.pow_le_pow_left ls 2
    rw [Nat.mul_pow, ← Nat.pow_mul] at b
    change L^2 ≤ 16*S^4 at b
    omega
  have short := quotient_bound hG hR
  change S ≤ 2*(G * yCount X G) at short
  have long := quotient_bound (show 0 < 8*G by omega) hS
  change L ≤ 2*((8*G)*xCount X G) at long
  have prod : L*S ≤ 32*G^2*(xCount X G*yCount X G) := by
    calc
      L*S ≤ (2*((8*G)*xCount X G))*(2*(G*yCount X G)) := Nat.mul_le_mul long short
      _ = ((2*8)*2)*(G*G)*(xCount X G*yCount X G) := by ac_rfl
      _ = _ := by rw [Nat.pow_two]
  calc
    X^3 = X^2*X := Nat.pow_succ ..
    _ ≤ (4*L^2)^2 * (64*S^4) := Nat.mul_le_mul (Nat.pow_le_pow_left xl 2) xs
    _ = 1024*(L*S)^4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow]
      change (16*L^4)*(64*S^4) = (16*64)*(L^4*S^4)
      ac_rfl
    _ ≤ (8*(L*S))^4 := by
      rw [Nat.mul_pow 8 (L*S) 4]
      exact Nat.mul_le_mul_right ((L*S)^4) (by decide : 1024 ≤ 8^4)
    _ ≤ (256*G^2*(xCount X G*yCount X G))^4 := by
      apply Nat.pow_le_pow_left
      have scale := Nat.mul_le_mul_left 8 prod
      simpa only [← Nat.mul_assoc] using scale

#print axioms grid_card_power
#print axioms dyadic_grid
end SunDyadicCoordinates
