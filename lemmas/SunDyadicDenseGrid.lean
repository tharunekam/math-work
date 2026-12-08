prelude
import Init.Data.AC
import Init.Omega
import Init.TacticsExtra
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Int.Pow

/-! A rectangle in prescribed residue classes containing a constant multiple
of X/G² coordinate pairs. Distinct pairs may have the same sum of squares. -/
namespace SunDyadicDenseGrid

def longCount (X G : Nat) := X.sqrt / (16*G)
def shortCount (X G : Nat) := X.sqrt / (4*G)

def longCoord (X G r i : Nat) := (X.sqrt/G + 1+i)*G + r%G
def shortCoord (G r j : Nat) := j*G + r%G

theorem long_strict (X G r : Nat) (pos : 0 < G) {i j : Nat} (h : i < j) :
    longCoord X G r i < longCoord X G r j :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h _) pos) _

theorem short_strict (G r : Nat) (pos : 0 < G) {i j : Nat} (h : i < j) :
    shortCoord G r i < shortCoord G r j :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h pos) _

private theorem residue (n G r : Nat) : (n*G+r%G)%G = r%G := by
  rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_mod]

theorem long_residue (X G r i : Nat) : longCoord X G r i % G = r % G := residue .. 
theorem short_residue (G r j : Nat) : shortCoord G r j % G = r % G := residue ..

private theorem long_limits (X G r i : Nat) (pos : 0<G) (hi : i < longCount X G) :
    X.sqrt < longCoord X G r i ∧ 8*longCoord X G r i ≤ 9*X.sqrt := by
  let L := X.sqrt
  let A := longCount X G
  have aw : 16*(A*G) ≤ L := by
    have h := Nat.div_mul_le_self L (16*G)
    change A*(16*G) ≤ L at h
    simpa only [← Nat.mul_assoc,Nat.mul_comm A 16] using h
  have h₁ := Nat.mod_lt L pos
  have h₂ := Nat.mod_lt r pos
  have eqn := Nat.div_add_mod L G
  rw [Nat.mul_comm G (L/G)] at eqn
  have h₃ := Nat.mul_le_mul_right G (show i+2 ≤ 2*A by change i<A at hi; omega)
  simp only [Nat.add_mul,Nat.mul_assoc] at h₃
  change L < (L/G+1+i)*G+r%G ∧ 8*((L/G+1+i)*G+r%G) ≤ 9*L
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem long_bounds (X G r i : Nat) (pos : 0<G) (hi : i < longCount X G) :
    X.sqrt+1 ≤ longCoord X G r i ∧
      longCoord X G r i ≤ X.sqrt+1+X.sqrt/8 ∧ longCoord X G r i ≤ 2*X.sqrt := by
  have h := long_limits X G r i pos hi
  omega

theorem short_bounds (X G r j : Nat) (pos : 0<G) (hj : j < shortCount X G) :
    4*shortCoord G r j ≤ X.sqrt ∧ shortCoord G r j ≤ 2*X.sqrt := by
  let B := shortCount X G
  have bw : 4*(B*G) ≤ X.sqrt := by
    have h := Nat.div_mul_le_self X.sqrt (4*G)
    change B*(4*G) ≤ X.sqrt at h
    simpa only [← Nat.mul_assoc,Nat.mul_comm B 4] using h
  have h := Nat.mul_le_mul_right G (show j+1 ≤ B from hj)
  rw [Nat.add_mul,Nat.one_mul] at h
  have remn := Nat.mod_lt r pos
  unfold shortCoord
  omega

/-- Every pair in the rectangle belongs to the same open dyadic interval. -/
theorem dense_grid (T X G x0 y0 i j : Nat) (pos : 0<G) (large : 8*(T+2)≤X)
    (hi : i < longCount X G) (hj : j < shortCount X G) :
    X < T+(longCoord X G x0 i)^2+(shortCoord G y0 j)^2 ∧
      T+(longCoord X G x0 i)^2+(shortCoord G y0 j)^2 < 2*X := by
  let x := longCoord X G x0 i
  let y := shortCoord G y0 j
  let L := X.sqrt
  have sx : L^2 ≤ X := by simpa only [Nat.pow_two] using Nat.sqrt_le X
  have bx : X < (L+1)^2 := by simpa only [Nat.pow_two] using Nat.lt_succ_sqrt X
  have hx := long_limits X G x0 i pos hi
  have hy := short_bounds X G y0 j pos hj
  have lower := Nat.pow_le_pow_left (show L+1 ≤ x from hx.1) 2
  have upper := Nat.pow_le_pow_left hx.2 2
  have short := Nat.pow_le_pow_left hy.1 2
  rw [Nat.mul_pow,Nat.mul_pow] at upper
  rw [Nat.mul_pow] at short
  change 64*x^2 ≤ 81*L^2 at upper
  change 16*y^2 ≤ L^2 at short
  change X < T+x^2+y^2 ∧ T+x^2+y^2 < 2*X
  omega

/-- The index pair is recoverable from its two coordinates. -/
theorem coordinate_pair_injective (X G x0 y0 : Nat) (pos : 0<G) {i j k l : Nat}
    (eq : (longCoord X G x0 i,shortCoord G y0 j) =
          (longCoord X G x0 k,shortCoord G y0 l)) : i=k ∧ j=l := by
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  constructor
  · rcases Nat.lt_trichotomy i k with h | e | h
    · exact False.elim ((Nat.ne_of_lt (long_strict X G x0 pos h)) hx)
    · exact e
    · exact False.elim ((Nat.ne_of_lt (long_strict X G x0 pos h)) hx.symm)
  · rcases Nat.lt_trichotomy j l with h | e | h
    · exact False.elim ((Nat.ne_of_lt (short_strict G y0 pos h)) hy)
    · exact e
    · exact False.elim ((Nat.ne_of_lt (short_strict G y0 pos h)) hy.symm)

private theorem quotient_bound {n m : Nat} (hm : 0<m) (fit : m ≤ n) :
    n ≤ 2*(m*(n/m)) := by
  have whole : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using fit)
  have first : m ≤ m*(n/m) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m whole
  have div := Nat.div_add_mod n m
  have remn := Nat.mod_lt n hm
  omega

theorem dense_card (X G : Nat) (pos : 0<G) (fit : 16*G ≤ X.sqrt) :
    X ≤ 1024*G^2*(longCount X G*shortCount X G) := by
  let L := X.sqrt
  let A := longCount X G
  let B := shortCount X G
  have a := quotient_bound (show 0<16*G by omega) fit
  have b := quotient_bound (show 0<4*G by omega) (show 4*G ≤ X.sqrt by omega)
  change L ≤ 2*((16*G)*A) at a
  change L ≤ 2*((4*G)*B) at b
  have sq : L*L ≤ 256*G^2*(A*B) := by
    calc
      L*L ≤ (2*((16*G)*A))*(2*((4*G)*B)) := Nat.mul_le_mul a b
      _ = ((2*16)*(2*4))*(G*G)*(A*B) := by ac_rfl
      _ = _ := by rw [Nat.pow_two]
  have ub := Nat.lt_succ_sqrt X
  change X < (L+1)*(L+1) at ub
  have lp : 0<L := Nat.lt_of_lt_of_le (by omega : 0<16*G) fit
  have step := Nat.mul_le_mul (show L+1 ≤ 2*L by omega) (show L+1 ≤ 2*L by omega)
  have form : (2*L)*(2*L) = 4*(L*L) := by
    change (2*L)*(2*L) = (2*2)*(L*L)
    ac_rfl
  rw [form] at step
  have scaled : 4*(L*L) ≤ 1024*G^2*(A*B) := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 4 sq
  change X ≤ 1024*G^2*(A*B)
  exact Nat.le_trans (Nat.le_of_lt ub) (Nat.le_trans step scaled)

#print axioms long_bounds
#print axioms short_bounds
#print axioms dense_grid
#print axioms coordinate_pair_injective
#print axioms dense_card
end SunDyadicDenseGrid
