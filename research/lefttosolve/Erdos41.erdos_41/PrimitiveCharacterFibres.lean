module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.PrimitiveCharacterFibres

def Supported (A : Nat → Prop) (row : List Nat) : Prop := ∀ a ∈ row, A a

def Unique (h : Nat) (A : Nat → Prop) : Prop :=
  ∀ X Y : List Nat, Supported A X → Supported A Y →
    X.length = h → Y.length = h → X.sum = Y.sum → X.Perm Y

private theorem joined {A : Nat → Prop} {X Y : List Nat}
    (hx : Supported A X) (hy : Supported A Y) : Supported A (X ++ Y) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx _ h
  · exact hy _ h

theorem padded {A : Nat → Prop} {h k a : Nat} (ha : A a) (u : Unique h A)
    (le : k ≤ h) : Unique k A := by
  intro X Y hx hy lx ly sum
  let tail := List.replicate (h-k) a
  have st : Supported A tail := by
    intro x hi
    have eq : x=a := List.eq_of_mem_replicate hi
    exact eq ▸ ha
  apply (List.perm_append_right_iff tail).mp
  apply u _ _ (joined hx st) (joined hy st)
  · simp only [List.length_append,tail,List.length_replicate,lx]
    omega
  · simp only [List.length_append,tail,List.length_replicate,ly]
    omega
  · simp only [List.sum_append_nat,sum]

def Proper (X Y : List Nat) : Prop := ∀ a ∈ X, a ∈ Y → False

private theorem separated {X Y : List Nat} (hp : Proper X Y) (a : Nat) :
    X.count a = 0 ∨ Y.count a = 0 := by
  rcases Nat.eq_zero_or_pos (X.count a) with hx|hx
  · exact Or.inl hx
  rcases Nat.eq_zero_or_pos (Y.count a) with hy|hy
  · exact Or.inr hy
  exact False.elim (hp a (List.count_pos_iff.mp hx) (List.count_pos_iff.mp hy))

/-- Each primitive signed fibre through order h fixes both multiplicity lists.
The prescribed positive and negative arities are the same on both presentations. -/
theorem multiplicities {A : Nat → Prop} {h a : Nat} (ha : A a) (u : Unique h A)
    {X Y V W : List Nat}
    (hx : Supported A X) (hy : Supported A Y) (hv : Supported A V) (hw : Supported A W)
    (px : Proper X Y) (pv : Proper V W)
    (lpos : X.length = V.length) (lneg : Y.length = W.length)
    (size : X.length + Y.length ≤ h) (label : X.sum + W.sum = V.sum + Y.sum) :
    X.Perm V ∧ Y.Perm W := by
  have ph := padded ha u size (X++W) (V++Y) (joined hx hw) (joined hv hy)
    (by simp only [List.length_append,lneg]) (by simp only [List.length_append,lpos])
    (by simpa only [List.sum_append_nat] using label)
  have split (i : Nat) : X.count i = V.count i ∧ Y.count i = W.count i := by
    have c := ph.count_eq i
    simp only [List.count_append] at c
    have x := separated px i
    have v := separated pv i
    omega
  exact ⟨List.perm_iff_count.mpr (fun i => (split i).1),
    List.perm_iff_count.mpr (fun i => (split i).2)⟩

theorem entropy_constants :
    (320*31^3 > 16^3*48^2) ∧
    (2048^2*(500-320)^2 > 2*(320*500)^2) ∧
    (576*2^3 = 2*4^3*6^2) := by decide

end Erdos41.PrimitiveCharacterFibres
#print axioms Erdos41.PrimitiveCharacterFibres.padded
#print axioms Erdos41.PrimitiveCharacterFibres.multiplicities
#print axioms Erdos41.PrimitiveCharacterFibres.entropy_constants
