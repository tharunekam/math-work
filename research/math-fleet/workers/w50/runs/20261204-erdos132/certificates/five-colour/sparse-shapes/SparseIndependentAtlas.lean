module
public import SparseMarkedAtlas
public section
namespace Erdos132.SparseMarkedAtlas.Independent

structure Row where
  word : Nat
  scopes : List Nat

@[expose] def Free {n : Nat} (word mask : Nat) : Prop :=
  ∀ i j : Fin n, i≠j → mask.testBit i.val=true → mask.testBit j.val=true → unpack word i j=false

instance {n} (w m : Nat) : Decidable (Free (n:=n) w m) := by unfold Free; infer_instance

@[expose] def Covers {n : Nat} (r : Row) : Prop :=
  ∀ i j : Fin n, i≠j → unpack r.word i j=false →
    r.scopes.any (fun mask => mask.testBit i.val && mask.testBit j.val)=true

instance {n} (r : Row) : Decidable (Covers (n:=n) r) := by unfold Covers; infer_instance

@[expose] def okay (n : Nat) (r : Row) : Bool :=
  r.scopes.all (fun mask => decide (Free (n:=n) r.word mask)) && decide (Covers (n:=n) r)

theorem free_of_okay {n : Nat} {r : Row} (h : okay n r=true) {scope : Nat} (s : scope∈r.scopes) :
    Free (n:=n) r.word scope :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 scope s)

theorem covering_of_okay {n : Nat} {r : Row} (h : okay n r=true) (i j : Fin n)
    (ne : i≠j) (edge : unpack r.word i j=false) :
    ∃ scope∈r.scopes, scope.testBit i.val=true ∧ scope.testBit j.val=true := by
  have all : Covers (n:=n) r := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have ev := all i j ne edge
  simpa only [List.any_eq_true,Bool.and_eq_true] using ev

end Erdos132.SparseMarkedAtlas.Independent
#print axioms Erdos132.SparseMarkedAtlas.Independent.covering_of_okay
