module

prelude
public import CubicLimitBins

@[expose] public section
namespace Erdos41.CubicDilationObstruction
open CubicLimitBins CubicLimitPacking

noncomputable def count (A : Set ℕ) (n : ℕ) := (prefix A (n^3)).card

/-- The error allowed at dilation d is one base radius v in the count. -/
def LinearAt (A : Set ℕ) (v d : ℕ) : Prop :=
  count A (d*v)≤d*count A v+v ∧ d*count A v≤count A (d*v)+v

def levels (P : ℕ) := 4*(108*(4*P))^3+2

def radius (P : ℕ) :=
  let L := levels P
  (5*8^L+1)*(108*4^L)^3*(4*P)

private theorem large_block (A : Set ℕ) (P v u h : ℕ) (hp : 0<h)
    (dense : v≤P*count A v)
    (lo : LinearAt A v (u*(4*P))) (hi : LinearAt A v ((u+h)*(4*P))) :
    v*h≤(block A ((u*(4*P)*v)^3) (((u+h)*(4*P)*v)^3)).card := by
  have ends : (u*(4*P)*v)^3≤((u+h)*(4*P)*v)^3 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right v (Nat.mul_le_mul_right (4*P) (by omega : u≤u+h))) 3
  rw [card_block A _ _ ends]
  change v*h≤count A ((u+h)*(4*P)*v)-count A (u*(4*P)*v)
  have budget := Nat.mul_le_mul_left (4*h) dense
  have one := Nat.mul_le_mul_left v (show 1≤h by omega)
  rw [Nat.mul_one] at one
  have id : (u+h)*(4*P)*count A v=u*(4*P)*count A v+(4*h)*(P*count A v) := by ring
  have upper := lo.1
  have lower := hi.2
  rw [id] at lower
  rw [show 4*h*v=4*(v*h) by ring] at budget
  omega

/-- If at least v/P points occur before v³, one bounded integer multiplier
has an error exceeding v in absolute counting units. All bounds are explicit. -/
theorem exists_dilation (A : Set ℕ) (B3 : NtupleCondition A 3) (P v : ℕ)
    (pp : 0<P) (vp : 0<v) (dense : v≤P*count A v) :
    ∃d,2≤d ∧ d≤radius P ∧ ¬LinearAt A v d := by
  classical
  by_contra! no
  let L := levels P
  let B := 108*4^L
  let S := 4*P
  let H := (B*S*v)^3
  have all (d : ℕ) (d0 : 0<d) (cap : d≤radius P) : LinearAt A v d := by
    by_cases d1 : d=1
    · subst d
      simp [LinearAt]
    · exact no d (by omega) cap
  have counts (k : ℕ) (hk : k<L) (b : ℕ) (low : 8^k≤b) (high : b<5*8^k) :
      amount L v k≤(block A (b*H) ((b+1)*H)).card := by
    have b0 : 0<b := lt_of_lt_of_le (Nat.pow_pos (by decide)) low
    obtain ⟨u,up,left,right⟩ := CubicLimitCells.shell_cube L k b hk b0 (by omega)
    let h := 4^(L-k)
    have hp : 0<h := Nat.pow_pos (by decide)
    have highL := Nat.pow_le_pow_right (by decide : 0<8) (Nat.le_of_lt hk)
    have s0 : 0<S := Nat.mul_pos (by decide) pp
    have cap : (u+h)*S≤radius P := by
      have small := Nat.le_self_pow (by decide : (3:ℕ)≠0) (u+h)
      have decomp : u+h≤(b+1)*B^3 := le_trans small right
      have outer := Nat.mul_le_mul_right (B^3) (show b+1≤5*8^L+1 by omega)
      exact Nat.mul_le_mul_right _ (le_trans decomp outer)
    have leftcap : u*S≤radius P :=
      (Nat.mul_le_mul_right S (show u≤u+h by omega)).trans cap
    have many := large_block A P v u h hp dense (all _ (Nat.mul_pos up s0) leftcap)
      (all _ (Nat.mul_pos (by omega) s0) cap)
    have e₁ : b*H≤(u*S*v)^3 := by
      calc
        _ = (b*B^3)*(S*v)^3 := by unfold H; ring
        _ ≤ u^3*(S*v)^3 := Nat.mul_le_mul_right _ left
        _ = _ := by ring
    have e₂ : ((u+h)*S*v)^3≤(b+1)*H := by
      calc
        _ = (u+h)^3*(S*v)^3 := by ring
        _ ≤ ((b+1)*B^3)*(S*v)^3 := Nat.mul_le_mul_right _ right
        _ = _ := by unfold H; ring
    exact many.trans (Finset.card_le_card (block_mono A _ _ _ _ e₁ e₂))
  have packed := capacity_of_counts A B3 L v H counts
  have powid : ((4:ℕ)^L)^3=64^L := by
    change ((4:ℕ)^L)^3=(4^3)^L
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  have factor : 4*H=(4*(108*S)^3)*(v^3*64^L) := by
    calc
      _ = 4*(108*S)^3*(v^3*(4^L)^3) := by unfold H B; ring
      _ = _ := by rw [powid]
  rw [factor] at packed
  have pos : 0<v^3*64^L := Nat.mul_pos (Nat.pow_pos vp) (Nat.pow_pos (by decide))
  change (4*(108*S)^3+2)*(v^3*64^L)≤(4*(108*S)^3)*(v^3*64^L)+1 at packed
  rw [Nat.add_mul] at packed
  omega

end Erdos41.CubicDilationObstruction
#print axioms Erdos41.CubicDilationObstruction.exists_dilation
