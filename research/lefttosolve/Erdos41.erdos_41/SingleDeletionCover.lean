module
prelude
public import FrontierBitset

@[expose] public section
namespace Erdos41.SingleDeletionCover

def marked : List Nat → Nat
  | [] => 0
  | a::s => 2^a ||| marked s

theorem mark_mem (s : List Nat) (x : Nat) (h : (marked s).testBit x=true) : x∈s := by
  induction s with
  | nil => simp [marked] at h
  | cons a s ih =>
    by_cases eq : a=x
    · exact List.mem_cons.mpr (Or.inl eq.symm)
    · have no : (2^a:Nat).testBit x=false := by simp [eq,Ne.symm eq]
      have tail : (marked s).testBit x=true := by simpa [marked,no] using h
      exact List.mem_cons_of_mem a (ih tail)

def keep (row : List Nat) (a : Nat) := row.filter (fun y => decide (y≠a))

def Covered (row except : List Nat) (a n : Nat) : Prop :=
  ((FrontierBitset.blocked (keep row a) ||| marked (row++except)) &&& (2^n-1))=2^n-1

instance (row except : List Nat) (a n : Nat) : Decidable (Covered row except a n) := by
  unfold Covered
  infer_instance

theorem only {P : Nat → Prop} (unique : PrefixTransplant.B3 P)
    (row except : List Nat) (a n x : Nat) (inside : ∀y∈keep row a,P y)
    (fresh : x∉row) (small : x<n) (hx : P x) (cover : Covered row except a n) :
    x∈except := by
  have mask : (2^n-1).testBit x=true := by simp [small]
  have flag := congrArg (fun m : Nat => m.testBit x) cover
  change (((FrontierBitset.blocked (keep row a) ||| marked (row++except)) &&& (2^n-1)).testBit x)=
    (2^n-1).testBit x at flag
  rw [Nat.testBit_and,mask,Nat.testBit_or] at flag
  by_cases h : (FrontierBitset.blocked (keep row a)).testBit x=true
  · have new : x∉keep row a := fun bad => fresh (List.mem_filter.mp bad).1
    exact False.elim ((FrontierBitset.blocked_excludes unique (keep row a) inside x new h) hx)
  · have mark : (marked (row++except)).testBit x=true := by
      cases b : (FrontierBitset.blocked (keep row a)).testBit x <;>
        cases c : (marked (row++except)).testBit x <;> simp_all
    exact (List.mem_append.mp (mark_mem _ _ mark)).resolve_left fresh

end Erdos41.SingleDeletionCover
#print axioms Erdos41.SingleDeletionCover.mark_mem
#print axioms Erdos41.SingleDeletionCover.only
