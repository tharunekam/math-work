import W51ForcedSparseSeed

namespace W51.SparseFour
open W51.ForcedSparseSeed (check seek)

/-- A half-open range of independently checkable Boolean assertions. -/
def band (f : Nat → Bool) (start count : Nat) :=
  (List.range count).all (fun i => f (start+i))

theorem band_iff (f : Nat → Bool) (start count : Nat) :
    band f start count=true ↔ ∀ i,i<count → f (start+i)=true := by
  constructor
  · intro tested i hi
    exact List.all_eq_true.mp tested i (List.mem_range.mpr hi)
  · intro every
    apply List.all_eq_true.mpr
    intro i inside
    exact every i (List.mem_range.mp inside)

theorem join_bands (f : Nat → Bool) (start left right : Nat)
    (first : band f start left=true) (second : band f (start+left) right=true) :
    band f start (left+right)=true := by
  apply (band_iff f start (left+right)).mpr
  intro i hi
  by_cases small : i<left
  · exact (band_iff f start left).mp first i small
  · have later := (band_iff f (start+left) right).mp second (i-left) (by omega)
    simpa only [show start+left+(i-left)=start+i by omega] using later

theorem single (f : Nat → Bool) (first : Nat) (tested : f first=true) :
    band f first 1=true := by
  apply (band_iff f first 1).mpr
  intro i before
  have zero : i=0 := by omega
  simpa only [zero,Nat.add_zero] using tested

def children (p z cap r seed low i : Nat) :=
  check p z cap r (2^(low+i)+seed) (low+i+1)

theorem grow (p z cap r seed low t : Nat) (hit : seek p z cap 0 seed=some t)
    (next : band (children p z cap r seed low) 0 (t+1-low)=true) :
    check p z cap (r+1) seed low=true := by
  rw [check,hit]
  simpa only [band,children,Nat.zero_add] using next

def roots (period cap word : Nat) := check period word cap 4 0 0

def deadline : Nat → Nat
  | 1 => 9
  | 2 => 33
  | 3 => 37
  | 4 => 76
  | 5 => 102
  | 6 => 127
  | 7 => 156
  | 8 => 195
  | 9 => 239
  | _ => 0

/-- Transfer one verified finite code interval to every physical trajectory
for that clock, including arbitrary positions of the four occupied cells. -/
theorem physical_of_band (p cap : Nat) (positive : 0<p)
    (passed : band (roots p cap) 1 (2^p-1)=true)
    (xs : List Nat) (order : W51.ForcedSparseSeed.Ordered 0 xs) (few : xs.length≤4)
    (w : Nat → Bool) (period : ∀ t,w (t+p)=w t) (black : ∃ t,w t=true)
    (X : Nat → Nat → Bool) (dynamics : W51.ForcedHalf.Evolves w X)
    (initial : ∀ j,X 0 j=(W51.ForcedSparseSeed.place 0 xs).testBit j) :
    ∃ t,t<cap ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨z,alive,small,repr⟩ := W51.ForcedWordReduction.encoded_nonwhite w p positive period black
  have tested := (band_iff _ _ _).mp passed (z-1) (by omega)
  have done : check p z cap 4 0 0=true := by
    simpa only [roots,show 1+(z-1)=z by omega] using tested
  obtain ⟨t,early,on,hit⟩ := W51.ForcedSparseSeed.sound p z cap 4 0 0 xs order (by decide) few done
  rw [repr] at on hit
  exact ⟨t,early,on,(W51.ForcedWordReduction.from_initial w X (W51.ForcedSparseSeed.place 0 xs)
    dynamics initial t 0).trans hit⟩

#print axioms physical_of_band
#print axioms band_iff
#print axioms join_bands
#print axioms single
#print axioms grow
end W51.SparseFour
