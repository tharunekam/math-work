module
prelude
public import MovingSignedGrid
public import MovingSignedEnvelope
public import MovingRankDoublings

@[expose] public section
namespace Erdos41.MovingSignedRanges
open CrossingHorizon SmoothStretchCrossing MovingSignedGrid

theorem edge (b t j : Nat) (tp : 0<t) (jt : j≤2*t) :
    b+8*scale b t j≤b*2^(24*t) := by
  have exp := Nat.pow_le_pow_right (by decide : 0<2) (show 8*t+j≤10*t by omega)
  have eq : 8*scale b t j=b*(32*2^(8*t+j)) := by
    rw [Nat.pow_add]; dsimp only [scale,unit]; grind only
  rw [eq]
  have large : 1≤2^(10*t) := Nat.pow_pos (by decide)
  have part := Nat.mul_le_mul_left 32 exp
  have up : 1+32*2^(8*t+j)≤2^(10*t+6) := by
    rw [Nat.pow_add]
    change 1+32*2^(8*t+j)≤2^(10*t)*64
    omega
  have more := Nat.pow_le_pow_right (by decide : 0<2) (show 10*t+6≤24*t by omega)
  have paid := Nat.mul_le_mul_left b (Nat.le_trans up more)
  simpa only [Nat.mul_add,Nat.mul_one] using paid

def value (f : Nat → Nat) (b t j : Nat) := 8*f (4*scale b t j)

theorem rank_eq (b t j : Nat) : (4*scale b t 0)*2^j=4*scale b t j := by
  dsimp only [scale]; rw [Nat.pow_zero,Nat.mul_one]; ac_rfl

theorem doubles (f : Nat → Nat) (b t j : Nat) :
    2*value f b t j≤value f b t (j+1) ↔ 2*f (4*scale b t j)≤f (8*scale b t j) := by
  have eq : 4*scale b t (j+1)=8*scale b t j := by
    dsimp only [scale]; rw [Nat.pow_succ]; grind only
  dsimp only [value]; rw [eq]; omega

theorem count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t D u w : Nat) (bp : 0<b) (constant : 36*D≤2^u) (factor : 144*D≤2^w)
    (cap : ∀j,j≤2*t → 8*f (4*scale b t j)≤D*(4*scale b t j)^3) :
    4*t≤u+w*MovingRankDoublings.goodCount (value f b t) (2*t) := by
  have raw := MovingRankDoublings.count (value f b t) (4*scale b t 0) D (2*t) u w
    (Nat.mul_pos (by decide) (positive bp t 0)) constant factor
    (fun j _ => by rw [rank_eq]; exact cubic_rank f inc valid (positive bp t j))
    (fun j step => by rw [rank_eq]; exact cap j step)
  omega

end Erdos41.MovingSignedRanges
#print axioms Erdos41.MovingSignedRanges.edge
#print axioms Erdos41.MovingSignedRanges.doubles
#print axioms Erdos41.MovingSignedRanges.count
