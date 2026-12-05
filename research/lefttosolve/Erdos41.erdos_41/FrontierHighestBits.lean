module
prelude
public import FrontierCachedSearch
public import FrontierDecision

@[expose] public section
namespace Erdos41.FrontierHighestBits

/-- Inspect the largest remaining set bit and clear it before the recursive
call. Exhaustion of fuel with an unchecked bit fails the certificate. -/
def all (p : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m==0
  | fuel+1, m => if m=0 then true else
      let x := m.log2
      p x && all p fuel (m ^^^ (2^x))

theorem at_bit (p : Nat → Bool) (fuel m i : Nat) (hit : m.testBit i=true)
    (checked : all p fuel m=true) : p i=true := by
  induction fuel generalizing m with
  | zero =>
    have e : m=0 := by simpa [all] using checked
    simp [e] at hit
  | succ f ih =>
    have nz : m≠0 := by rintro rfl; simp at hit
    have both : p m.log2=true ∧ all p f (m ^^^ 2^m.log2)=true := by
      simpa [all,nz] using checked
    by_cases eq : m.log2=i
    · exact eq ▸ both.1
    · apply ih _ _ both.2
      simp [Nat.testBit_xor,Nat.testBit_two_pow,eq,Ne.symm eq,hit]

private theorem mask_bound (block : List Nat → Nat) (cap : Nat) (r : List Nat) :
    FrontierSearch.available block cap r<2^(2^(cap.log2+1)) := by
  let m := 2^(cap+1)-1
  have p := Nat.two_pow_pos (cap+1)
  have lim : m<2^(cap+1) := by dsimp [m]; omega
  have capBound := Nat.lt_log2_self (n:=cap)
  apply Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow lim (Nat.lt_of_le_of_lt Nat.and_le_left lim))
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The same signed-coefficient tree, with sparse scans of the available
coordinates. Its output can be consumed by any existing cached certificate. -/
def empty (ceiling : Nat) (d : Nat → Nat) :
    Nat → Nat → List Nat → FrontierCachedGrid.Grid → Bool
  | 0, _, _, _ => false
  | k+1, depth, row, grid =>
    let cap := d (depth+1)
    let two := grid.a31 >>> ceiling
    let one := grid.a32 >>> (2*ceiling)
    let available := FrontierSearch.available (fun _ => one) cap row
    all (fun x => two.testBit (2*x) ||
      if x≤ceiling then empty ceiling d k (depth+1) (x::row)
        (FrontierCachedGrid.step grid x (ceiling-x))
      else FrontierCandidates.empty d k (depth+1) (x::row)) (cap+1) available

theorem certifies (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (r : List Nat)
    (g : FrontierCachedGrid.Grid) (done_ : empty ceiling d k depth r g=true) :
    FrontierCachedSearch.empty ceiling d k depth r g=true := by
  induction k generalizing depth r g with
  | zero => simp [empty] at done_
  | succ k ih =>
    simp only [empty] at done_
    simp only [FrontierCachedSearch.empty]
    apply FrontierDecision.all_bits _ _ _ _ (mask_bound _ _ _)
    intro i _ hit
    have one := at_bit _ _ _ i hit done_
    simp only [Nat.zero_add]
    by_cases small : i≤ceiling
    · cases flag : (g.a31 >>> ceiling).testBit (2*i) with
      | false =>
        simp only [flag,Bool.false_or,small,↓reduceIte] at one ⊢
        exact ih _ _ _ one
      | true => simp [flag]
    · simpa [small] using one

/-- Drop-in soundness wrapper for the original root API. -/
theorem run (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (r : List Nat)
    (verified : empty ceiling d k depth r (FrontierCachedGrid.build ceiling r)=true) :
    FrontierCachedSearch.run ceiling d k depth r=true :=
  certifies ceiling d k depth r _ verified

end Erdos41.FrontierHighestBits
#print axioms Erdos41.FrontierHighestBits.at_bit
#print axioms Erdos41.FrontierHighestBits.run
