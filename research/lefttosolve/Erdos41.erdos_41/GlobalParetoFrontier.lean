module
prelude
public import UnboundedSuffixCertificate
public import SortedTripleMask

@[expose] public section
namespace Erdos41.GlobalParetoFrontier
open SuffixPareto

/-- The entries in the deadline vector bound all sites after the initial zero. -/
def Feasible (d : List Nat) : Prop :=
  ∃ s : List Nat, (0::s).Pairwise (· < ·) ∧ PrefixTransplant.B3 (fun z => z∈0::s) ∧ Below s d

private theorem lengths (s d : List Nat) (h : Below s d) : s.length=d.length := by
  induction s generalizing d with
  | nil =>
    cases d with
    | nil => rfl
    | cons z d => exact False.elim h
  | cons a s ih =>
    cases d with
    | nil => exact False.elim h
    | cons z d =>
      obtain ⟨_,hd⟩ := h
      exact congrArg Nat.succ (ih d hd)

private theorem transitive (a b c : List Nat) (ab : Below a b) (bc : Below b c) : Below a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => exact bc
    | cons x b => exact False.elim ab
  | cons x a ih =>
    cases b with
    | nil => exact False.elim ab
    | cons y b =>
      cases c with
      | nil => exact False.elim bc
      | cons z c => exact ⟨Nat.le_trans ab.1 bc.1,ih b c ab.2 bc.2⟩

def witness (s : List Nat) : Bool :=
  decide ((0::s).Pairwise (· < ·)) &&
    (SortedTripleMask.run 0 ((SortedTripleMask.triples (0::s)).map List.sum)).isSome

theorem exact_iff (k : Nat) (faces : List (List Nat))
    (closed : UnboundedSuffixCertificate.check k 0 [0] faces=true)
    (actual : faces.all witness=true) (d : List Nat) (hd : d.length=k) :
    Feasible d ↔ ∃ f∈faces,Below f d := by
  constructor
  · rintro ⟨s,inc,uniq,sd⟩
    obtain ⟨after,up⟩ := List.pairwise_cons.mp inc
    have eq : s.length=k := (lengths s d sd).trans hd
    have sc : UnboundedSuffixCertificate.check s.length 0 [0] faces=true := by simpa only [eq] using closed
    obtain ⟨f,hf,fs⟩ := UnboundedSuffixCertificate.covers uniq s up
      (fun z h => List.mem_cons_of_mem 0 h) 0 [0]
      (by intro z hz; simp at hz; subst z; simp)
      (by intro z hz; simp at hz; omega) after faces sc
    exact ⟨f,hf,transitive f s d fs sd⟩
  · rintro ⟨f,hf,fd⟩
    have checked := List.all_eq_true.mp actual f hf
    simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨f,checked.1,SortedTripleMask.b3_of_pass _ checked.2,fd⟩

end Erdos41.GlobalParetoFrontier
#print axioms Erdos41.GlobalParetoFrontier.exact_iff
