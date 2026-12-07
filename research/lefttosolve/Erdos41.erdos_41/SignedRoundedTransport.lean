module
prelude
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.List.Nat.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.SignedRoundedTransport

/-- Common rational slope and intercept; the input may be a negative signed label. -/
def round (p q c x : Int) := (p*x+c)/q

private theorem one (p q c x : Int) (hq : 0<q) (hc : 0≤c) (ht : c<q) :
    -(q-1)≤q*round p q c x-p*x ∧ q*round p q c x-p*x≤q-1 := by
  have e := Int.emod_add_mul_ediv (p*x+c) q
  have lo := Int.emod_nonneg (p*x+c) (by omega : q≠0)
  have hi := Int.emod_lt_of_pos (p*x+c) hq
  unfold round
  omega

private theorem summed (p q c : Int) (xs : List Int)
    (hq : 0<q) (hc : 0≤c) (ht : c<q) :
    -((q-1)*xs.length)≤q*(xs.map (round p q c)).sum-p*xs.sum ∧
    q*(xs.map (round p q c)).sum-p*xs.sum≤(q-1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := one p q c x hq hc ht
    simp only [List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,
      List.map_cons,List.sum_cons,Int.mul_add,Int.mul_one]
    omega

/-- Rounding each coordinate and then taking a signed sum changes the rounded
label by at most the number of coordinates, even for a negative original sum. -/
theorem distance (p q c : Int) (xs ys : List Int) (hq : 0<q) (hc : 0≤c) (ht : c<q) :
    let k : Int := (xs.length:Int)+ys.length
    let diff := (xs.map (round p q c)).sum-(ys.map (round p q c)).sum-round p q c (xs.sum-ys.sum)
    (-k ≤ diff ∧ diff ≤ k) := by
  dsimp only
  have ax := summed p q c xs hq hc ht
  have ay := summed p q c ys hq hc ht
  have ar := one p q c (xs.sum-ys.sum) hq hc ht
  simp only [Int.sub_mul,Int.one_mul,Int.mul_sub] at ax ay ar
  let d := (xs.map (round p q c)).sum-(ys.map (round p q c)).sum-round p q c (xs.sum-ys.sum)
  let k : Int := (xs.length:Int)+ys.length
  change -k≤d ∧ d≤k
  constructor
  · apply Classical.byContradiction
    intro h
    have z := Int.mul_le_mul_of_nonneg_left (show d≤ -k-1 by omega) (show 0≤q by omega)
    dsimp [d,k] at z
    simp only [Int.mul_sub,Int.mul_neg,Int.mul_add,Int.mul_one] at z
    omega
  · apply Classical.byContradiction
    intro h
    have z := Int.mul_le_mul_of_nonneg_left (show k+1≤d by omega) (show 0≤q by omega)
    dsimp [d,k] at z
    simp only [Int.mul_sub,Int.mul_add,Int.mul_one] at z
    omega

end Erdos41.SignedRoundedTransport
#print axioms Erdos41.SignedRoundedTransport.distance
