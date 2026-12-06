import Lean

namespace W163.MinimalOddCircuit

def selectedParity : List (Bool × Bool) → Bool
  | [] => false
  | (b,v)::xs => (if b then v else false) ^^ selectedParity xs

def complementParity : List (Bool × Bool) → Bool
  | [] => false
  | (b,v)::xs => (if b then false else v) ^^ complementParity xs

def totalParity : List (Bool × Bool) → Bool
  | [] => false
  | (_,v)::xs => v ^^ totalParity xs

private theorem parityStep (b v s c : Bool) :
    (((if b then v else false) ^^ s) ^^
      ((if b then false else v) ^^ c)) = (v ^^ (s ^^ c)) := by
  cases b <;> cases v <;> cases s <;> cases c <;> decide

-- Splitting a finite circuit into a coefficient support and its complement.
theorem paritySplit (xs : List (Bool × Bool)) :
    (selectedParity xs ^^ complementParity xs) = totalParity xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,v⟩
    change (((if b then v else false) ^^ selectedParity xs) ^^
      ((if b then false else v) ^^ complementParity xs)) =
      (v ^^ totalParity xs)
    rw [parityStep, ih]

-- An odd total sign reverses the selected sign on complementation.
theorem complementFlips (xs : List (Bool × Bool))
    (h : totalParity xs = true) :
    complementParity xs = !(selectedParity xs) := by
  have h' := paritySplit xs
  rw [h] at h'
  cases hs : selectedParity xs <;>
    cases hc : complementParity xs <;> simp_all

-- Minimality of an odd circuit: the complement plus two vertices
-- would be shorter unless the original difference has weight at most two.
theorem smallWeightOfMinimal (m w : Nat)
    (hw : w ≤ m) (hmin : m ≤ m-w+2) : w ≤ 2 := by
  omega

-- Six-point upper bound per fiber forces all fibers full at equality.
theorem sharpAllFull (q f total : Nat)
    (hf : f ≤ q) (hbound : total ≤ 5*q+f)
    (heq : total = 6*q) : f=q := by
  omega

-- Strict density 11/32 in the ambient space gives >1/2 full fibers.
theorem fullFibersMajority (q f total : Nat)
    (hbound : total ≤ 5*q+f) (hdensity : 11*q < 2*total) :
    q < 2*f := by
  omega

-- The derivative edge graph is a cut on translated triangles:
-- cancel the common diagonal and transfer a cross edge along an anchor path.
theorem translatedAnchorPath (xy xz zw wy yz : Bool)
    (h1 : ((xy ^^ xz) ^^ yz) = false)
    (h2 : ((yz ^^ zw) ^^ wy) = false) :
    xy = ((xz ^^ zw) ^^ wy) := by
  cases xy <;> cases xz <;> cases zw <;> cases wy <;> cases yz <;>
    simp_all

#print axioms paritySplit
#print axioms complementFlips
#print axioms smallWeightOfMinimal
#print axioms sharpAllFull
#print axioms fullFibersMajority
#print axioms translatedAnchorPath

end W163.MinimalOddCircuit
