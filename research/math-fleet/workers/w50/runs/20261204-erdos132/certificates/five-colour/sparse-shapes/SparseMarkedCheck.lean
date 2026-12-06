module
public import SparseMarkedAtlas
public section
namespace Erdos132.SparseMarkedAtlas

@[expose] def perm {n : Nat} (code : Nat) (i : Fin n) : Fin n :=
  ⟨((code/(16^i.val))%16)%n,Nat.mod_lt _ (by have hi := i.isLt; omega)⟩

@[expose] def rowIndex {n : Nat} (a b : Fin n) : Nat :=
  n * min a.val b.val + max a.val b.val

@[expose] def Checked {n : Nat} (targets : List Nat) (w : Nat)
    (witness : Nat → Nat×Nat) : Prop :=
  ∀ a b : Fin n, a≠b → unpack w a b=false →
    (witness (rowIndex a b)).1 ∈ targets ∧
    (∀ i j : Fin n, perm (witness (rowIndex a b)).2 i = perm (witness (rowIndex a b)).2 j → i=j) ∧
    ∀ i j : Fin n, add (unpack w) a b i j =
      unpack (witness (rowIndex a b)).1 (perm (witness (rowIndex a b)).2 i)
        (perm (witness (rowIndex a b)).2 j)

instance {n : Nat} (targets : List Nat) (w : Nat) (witness : Nat → Nat×Nat) :
    Decidable (Checked (n:=n) targets w witness) := by unfold Checked; infer_instance

theorem from_checked {n : Nat} {targets : List Nat} {w : Nat} {witness : Nat → Nat×Nat}
    (h : Checked (n:=n) targets w witness) (a b : Fin n) (ne : a≠b) (free : unpack w a b=false) :
    ∃ next∈targets, Relabel (add (unpack w) a b) (unpack next) := by
  rcases h a b ne free with ⟨mem,inj,edges⟩
  exact ⟨(witness (rowIndex a b)).1,mem,perm (witness (rowIndex a b)).2,inj,edges⟩

end Erdos132.SparseMarkedAtlas
#print axioms Erdos132.SparseMarkedAtlas.from_checked
