prelude
import PinnedFrontier

namespace Rule30CenterGap
open Rule30DyadicAnd (Orbit Law Seed)
open Rule30FirstDifference (cell)
open Rule30UniformRays (ray spec)

private theorem cone_white (x : Orbit) (law : Law x) (p k : Nat) (z : Int)
    (clear : ∀v : Int,z-(k:Int)≤v → v≤z+(k:Int) → x p v=false) :
    x (p+k) z=false := by
  induction k generalizing z with
  | zero => simpa only [Nat.add_zero] using clear z (by omega) (by omega)
  | succ k ih =>
    rw [Nat.add_succ,law,
      ih (z-1) (fun v lo hi=>clear v (by omega) (by omega)),
      ih z (fun v lo hi=>clear v (by omega) (by omega)),
      ih (z+1) (fun v lo hi=>clear v (by omega) (by omega))]
    rfl

/-- The first different bit from the seed at a dyadic time bounds an actual white
spatial interval immediately inside the right edge. -/
theorem gap_row (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) (z : Int)
    (lo : ((2^r:Nat):Int)-(ray x seed law r:Int)<z) (hi : z<((2^r:Nat):Int)) :
    x (2^r) z=false := by
  let j:=(((2^r:Nat):Int)-z).toNat
  have pos : 0<j:=by dsimp [j]; omega
  have lim : j<ray x seed law r:=by dsimp [j]; omega
  have a:=(spec x seed law r).2.2.2 j lim 0
  rw [Nat.zero_add] at a
  have initial : cell x j 0=false := by
    unfold cell
    rw [seed,decide_eq_false (by omega)]
  rw [initial] at a
  change x (2^r) (((2^r:Nat):Int)-(j:Int))=false at a
  rwa [show ((2^r:Nat):Int)-(j:Int)=z by dsimp [j]; omega] at a

/-- If the right-edge white interval crosses the origin, it gives a full stationary
white run between the dyadic age and that frontier offset. -/
theorem stationary_white (x : Orbit) (seed : Seed x) (law : Law x) (r u : Nat)
    (large : 2^r+u<ray x seed law r) : x (2^r+u) 0=false := by
  apply cone_white x law
  intro z lo hi
  have width:=(spec x seed law r).2.1
  apply gap_row x seed law r z <;> omega

def blackCount (x : Orbit) : Nat → Nat
  | 0 => 0
  | n+1 => blackCount x n+(x n 0).toNat

private theorem run_count (x : Orbit) (p k : Nat)
    (white : ∀i,i<k → x (p+i) 0=false) : blackCount x (p+k)=blackCount x p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,blackCount,white k (by omega),ih (fun i hi=>white i (by omega))]
    rfl

theorem equal_counts (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat)
    (large : 2^r≤ray x seed law r) :
    blackCount x (ray x seed law r)=blackCount x (2^r) := by
  let p:=2^r
  let e:=ray x seed law r
  have finish : p+(e-p)=e:=by change 2^r+(ray x seed law r-2^r)=ray x seed law r; omega
  have h:=run_count x p (e-p) (fun i hi=>stationary_white x seed law r i (by
    change p+i<e
    omega))
  exact (congrArg (blackCount x) finish).symm.trans h

/-- A denominator-free presentation of convergence to black density one half. -/
def HalfFrequency (x : Orbit) := ∀precision : Nat, ∃N, ∀n,N≤n →
  precision*n≤2*precision*blackCount x n+n ∧ 2*precision*blackCount x n≤precision*n+n

/-- Any actual orbit with the requested frequency must eventually have no macroscopic
excess of its first differing right coordinate over the dyadic time itself. -/
theorem half_forces_frontier (x : Orbit) (seed : Seed x) (law : Law x)
    (half : HalfFrequency x) (k : Nat) : ∃N,∀r,N≤2^r →
    k*(ray x seed law r-2^r)≤2^r := by
  obtain ⟨N,hN⟩:=half (2*k+1)
  refine ⟨N,?_⟩
  intro r size
  let p:=2^r
  let e:=ray x seed law r
  change k*(e-p)≤p
  by_cases small : e≤p
  · rw [Nat.sub_eq_zero_of_le small,Nat.mul_zero]
    omega
  · have large:p≤e:=by omega
    have flat : blackCount x e=blackCount x p:=equal_counts x seed law r large
    have atE:=(hN e (by change N≤e; omega)).1
    have atP:=(hN p size).2
    rw [flat,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at atE
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at atP
    have gap : k*e=k*p+k*(e-p) := by rw [←Nat.mul_add]; congr 1; omega
    omega

end Rule30CenterGap
#print axioms Rule30CenterGap.gap_row
#print axioms Rule30CenterGap.stationary_white
#print axioms Rule30CenterGap.equal_counts
#print axioms Rule30CenterGap.half_forces_frontier
