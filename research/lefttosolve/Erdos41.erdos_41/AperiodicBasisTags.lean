module
prelude
public import Init.Omega

@[expose] public section
namespace Erdos41.AperiodicBasisTags

/-- Uniqueness of nondecreasing triples of ranks, with repetitions. -/
def SortedB3 (a : Nat → Nat) : Prop :=
  ∀ i j k u v w, i ≤ j → j ≤ k → u ≤ v → v ≤ w →
    a i + a j + a k = a u + a v + a w → i = u ∧ j = v ∧ k = w

def digit (t : Bool) : Nat := if t then 1 else 0

def encode (a : Nat → Nat) (tag : Nat → Bool) (i : Nat) : Nat :=
  4 * a i + digit (tag i)

theorem digit_bound (t : Bool) : digit t ≤ 1 := by
  cases t <;> decide

theorem increasing (a : Nat → Nat) (tag : Nat → Bool)
    (inc : ∀ i j, i < j → a i < a j) :
    ∀ i j, i < j → encode a tag i < encode a tag j := by
  intro i j hi
  have h := inc i j hi
  have h1 := digit_bound (tag i)
  have h2 := digit_bound (tag j)
  unfold encode
  omega

theorem ordinary (a : Nat → Nat) (tag : Nat → Bool) (unique : SortedB3 a) :
    SortedB3 (encode a tag) := by
  intro i j k u v w ij jk uv vw eq
  apply unique i j k u v w ij jk uv vw
  have hi := digit_bound (tag i)
  have hj := digit_bound (tag j)
  have hk := digit_bound (tag k)
  have hu := digit_bound (tag u)
  have hv := digit_bound (tag v)
  have hw := digit_bound (tag w)
  unfold encode at eq
  omega

end Erdos41.AperiodicBasisTags

#print axioms Erdos41.AperiodicBasisTags.ordinary
#print axioms Erdos41.AperiodicBasisTags.increasing
