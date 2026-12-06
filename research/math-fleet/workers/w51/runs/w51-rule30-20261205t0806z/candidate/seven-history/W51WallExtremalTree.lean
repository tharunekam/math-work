import W51WallReverse
import W51ForcedPacked

/-! Complete backward tree of the common four-step image of the
width-60 extremal rows. The last of those four rows was supplied by
Rule30ZeroBoundaryDeathTimes. This classification itself has no
width bound on the competing starts. -/
namespace W51.WallExtremalTree

open W51.ForcedHalf W51.WallPreimages W51.WallReverse W51.ForcedPacked

def top : Nat := 0xdf8f19b8f2342843

def leaf (i : Nat) := [0xe77a4e77b62c630,0xe77a4e77b62c62f,0xe77a4e77b62c502,0xe77a4e77b62a8f9,0xe77a4e77b62c62c,0xe77a4e77b62c62b,0xe77a4e77b62c59e,0xe77a4e77b62c59d,0xe77a4e77b8f99b8,0xe77a4e77b8f99b7,0xe77a4e77b5022da,0xe77a4e77b5022e1,0xe77a4e77b8f99b4,0xe77a4e77b8f99c3,0xe77a4e77b8f99b6,0xe77a4e77b8f99b5].getD i 0

def orbit (i : Nat) := cells (fun _ => false) (leaf i)

set_option maxRecDepth 16000 in
theorem leaf_table : ∀ a : Fin 16, leaf a.val<2^60 ∧
    rows (fun _ => false) (leaf a.val) 4=top ∧
    (∀ t : Fin 4, orbit a.val t.val 0=a.val.testBit t.val) ∧
    (∀ wall edge : Bool, (recover (fun j => (leaf a.val).testBit j) wall edge 60).2=true) := by
  decide +kernel

/-- Each of the sixteen histories occurs and leads to the same full
row. Its four boundary readings distinguish its initial row. -/
theorem all_four_steps {X} (ex : Evolves (fun _ => false) X)
    (last : ∀ j, X 4 j=top.testBit j) :
    ∃ a : Fin 16, (∀ j, X 0 j=(leaf a.val).testBit j) ∧
      ∀ t : Fin 4, X t.val 0=a.val.testBit t.val := by
  let code := W51.SevenHistory.pack (fun t => X t 0) 4 0
  let a : Fin 16 := ⟨code,W51.SevenHistory.packed_bound _ _ _⟩
  have edge (t : Nat) (ht : t<4) : X t 0=a.val.testBit t := by
    simpa only [Nat.zero_add] using (W51.SevenHistory.packed_value (fun t => X t 0) 4 0 t ht).symm
  refine ⟨a,?_,fun t => edge t.val t.isLt⟩
  apply rewind ex (physical (fun _ => false) (leaf a.val)) 4 0
  · intro t ht
    simpa only [Nat.zero_add] using (edge t ht).trans ((leaf_table a).2.2.1 ⟨t,ht⟩).symm
  · intro j
    change X 4 j=(rows (fun _ => false) (leaf a.val) 4).testBit j
    rw [(leaf_table a).2.1,last j]

theorem leaf_unreachable {w X} (ex : Evolves w X) (t : Nat) (a : Fin 16)
    (finite : ∃ K, ∀ j, K≤j → X t j=false)
    (target : ∀ j, X (t+1) j=(leaf a.val).testBit j) : False := by
  apply no_finite_predecessor ex t 60 finite
  · intro j hj
    rw [target]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (leaf_table a).1
      (Nat.pow_le_pow_right Nat.zero_lt_two hj))
  · have row : X (t+1)=fun j => (leaf a.val).testBit j := funext target
    rw [row]
    exact (leaf_table a).2.2.2 (w t) (X t 0)

/-- No finite row can precede the four-step tree, even when an
arbitrary boundary forcing bit is supplied on the extra first tick. -/
theorem no_fifth_step {w X} (ex : Evolves w X)
    (quiet : ∀ t, w (1+t)=false) (finite : ∃ K, ∀ j, K≤j → X 0 j=false)
    (target : ∀ j, X 5 j=top.testBit j) : False := by
  let Y := fun t j => X (1+t) j
  have ey : Evolves (fun _ => false) Y := by
    constructor
    · intro t
      change X (1+(t+1)) 0=xor (X (1+t) 1) (X (1+t) 0 || false)
      rw [← Nat.add_assoc,ex.1,quiet]
    · intro t j
      change X (1+(t+1)) (j+1)=_
      rw [← Nat.add_assoc]
      exact ex.2 (1+t) j
  obtain ⟨a,eq,_⟩ := all_four_steps ey target
  exact leaf_unreachable ex 0 a finite eq

#print axioms leaf_table
#print axioms all_four_steps
#print axioms leaf_unreachable
#print axioms no_fifth_step
end W51.WallExtremalTree
