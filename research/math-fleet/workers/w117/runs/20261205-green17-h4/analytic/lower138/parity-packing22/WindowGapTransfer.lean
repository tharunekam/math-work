import PrefixSemantics

/-! Move a gap between equal-width red-count windows, keeping track of the overlap exactly. -/
namespace Green17WindowTransfer
open Green17Prefix204

theorem blocks (f : Nat → Bool) (start width floor blocks : Nat)
    (low : ∀ i : Nat, i<blocks → floor≤count f (start+i*width) width) :
    blocks*floor≤count f start (blocks*width) := by
  induction blocks with
  | zero => simp [count]
  | succ n ih =>
    have each := low n (by omega)
    have before := ih (fun i hi => low i (by omega))
    rw [Nat.succ_mul,Nat.succ_mul,count_join]
    omega

/-- Three consecutive groups of full windows bracket a displaced interval. The skipped
    and doubly counted pieces have the same length. -/
theorem move_gap (f : Nat → Bool) (s a b c t width floor : Nat)
    (before : ∀ i : Nat, i<a → floor≤count f (s+i*width) width)
    (middle : ∀ i : Nat, i<b → floor≤count f (s+a*width+t+i*width) width)
    (after : ∀ i : Nat, i<c → floor≤count f (s+a*width+b*width+i*width) width) :
    (a+b+c)*floor + count f (s+a*width) t ≤
      count f s (a*width+b*width+c*width) + count f (s+a*width+b*width) t := by
  let x := a*width
  let y := b*width
  let z := c*width
  have ha := blocks f s width floor a before
  have hb := blocks f (s+a*width+t) width floor b middle
  have hc := blocks f (s+a*width+b*width) width floor c after
  have part := count_join f s x (y+z)
  have whole := count_join f (s+x) y z
  have shifted := count_join f (s+x) t y
  have normal := count_join f (s+x) y t
  rw [Nat.add_comm t y] at shifted
  change a*floor≤count f s x at ha
  change b*floor≤count f (s+x+t) y at hb
  change c*floor≤count f (s+x+y) z at hc
  change (a+b+c)*floor + count f (s+x) t ≤ count f s (x+y+z)+count f (s+x+y) t
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc x y z]
  omega

/-- A 68-cell row with five reds and two central red neighbors needs a red
    point at 51 or 52. The four original blue-free windows start at 0, 17, 36, 51. -/
theorem middle_pair (f : Nat → Bool) (cap : count f 0 68≤5)
    (low : ∀ a : Nat, a+17≤68 → 1≤count f a 17)
    (r34 : f 34=true) (r35 : f 35=true) :
    f 51=true ∨ f 52=true := by
  have shift := move_gap f 0 2 1 1 2 17 1
    (fun i hi => low _ (by omega)) (fun i hi => low _ (by omega)) (fun i hi => low _ (by omega))
  change 4+count f 34 2 ≤ count f 0 68 + count f 51 2 at shift
  have center : count f 34 2=2 := by simp [count,r34,r35]
  cases x : f 51
  · cases y : f 52
    · have overlap : count f 51 2=0 := by simp [count,x,y]
      omega
    · exact Or.inr rfl
  · exact Or.inl rfl

#print axioms blocks
#print axioms move_gap
#print axioms middle_pair
end Green17WindowTransfer
