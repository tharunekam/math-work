import W51ForcedHalf
import W51SevenHistory

/-! For a fixed driver, the terminal row and the intervening boundary
observations uniquely recover the entire initial half.  Consequently
an even-black backward history of length k has at most 2^(k/2)
different initial rows over a fixed terminal row. -/
namespace W51.WallPreimages

open W51.ForcedHalf

private theorem cancel (a b c : Bool) (e : xor a c=xor b c) : a=b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem one_step {w X Y} (ex : Evolves w X) (ey : Evolves w Y) (t : Nat)
    (edge : X t 0=Y t 0) (later : ∀ j, X (t+1) j=Y (t+1) j) :
    ∀ j, X t j=Y t j := by
  have pair (j : Nat) : X t j=Y t j ∧ X t (j+1)=Y t (j+1) := by
    induction j with
    | zero =>
      refine ⟨edge,?_⟩
      have next := later 0
      rw [ex.1,ey.1,edge] at next
      exact cancel _ _ _ next
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      have next := later (j+1)
      rw [ex.2,ey.2,ih.1,ih.2] at next
      exact cancel _ _ _ next
  exact fun j => (pair j).1

theorem rewind {w X Y} (ex : Evolves w X) (ey : Evolves w Y) (k a : Nat)
    (edge : ∀ i, i<k → X (a+i) 0=Y (a+i) 0) (last : ∀ j, X (a+k) j=Y (a+k) j) :
    ∀ j, X a j=Y a j := by
  induction k generalizing a with
  | zero => exact last
  | succ k ih =>
    apply one_step ex ey a (edge 0 (by omega))
    apply ih (a+1)
    · intro i hi
      rw [show a+1+i=a+(i+1) by omega]
      exact edge (i+1) (by omega)
    · rw [show a+1+k=a+(k+1) by omega]
      exact last

def oddCode (X : Nat → Nat → Bool) (a k : Nat) :=
  W51.SevenHistory.pack (fun i => X (a+2*i+1) 0) (k/2) 0

theorem code_bound (X : Nat → Nat → Bool) (a k : Nat) : oddCode X a k<2^(k/2) :=
  W51.SevenHistory.packed_bound _ _ _

/-- The k/2 free bits suffice over any fixed terminal row and fixed
even observations; no bound on the spatial support is used. -/
theorem odd_injective {w X Y} (ex : Evolves w X) (ey : Evolves w Y) (a k : Nat)
    (even : ∀ i, i<k → i%2=0 → X (a+i) 0=Y (a+i) 0)
    (last : ∀ j, X (a+k) j=Y (a+k) j) (codes : oddCode X a k=oddCode Y a k) :
    ∀ j, X a j=Y a j := by
  apply rewind ex ey k a _ last
  intro i hi
  by_cases h : i%2=0
  · exact even i hi h
  · have inside : i/2<k/2 := by omega
    have bit := congrArg (fun x : Nat => x.testBit (i/2)) codes
    change (oddCode X a k).testBit (i/2)=(oddCode Y a k).testBit (i/2) at bit
    rw [oddCode,oddCode,W51.SevenHistory.packed_value _ _ _ _ inside,
      W51.SevenHistory.packed_value _ _ _ _ inside] at bit
    simpa only [show a+2*(0+i/2)+1=a+i by omega] using bit

#print axioms one_step
#print axioms rewind
#print axioms code_bound
#print axioms odd_injective
end W51.WallPreimages
