module
public import TriangleJoin
public import ProfileMask
public section
namespace Erdos132.Coverage.ProjectionRow
open Erdos132.Coverage.ProfileMask Erdos132.Coverage.TriangleJoin

@[expose] def profileMask (s : List Profile) : Nat := unionMask (fun x => 2^x.val) s
@[expose] def adjacencyMask (s : List Edge) (c : Fin 4) : Nat :=
  unionMask (fun e => if e.shade=c then 2^e.dst.val else 0) s

theorem mem_of_profile (s : List Profile) (x : Profile) (h : (profileMask s).testBit x.val=true) :
    x ∈ s := by
  obtain ⟨y,mem,bit⟩ := hit_of_union _ s x.val h
  have eq : y.val=x.val := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using bit)
  exact (Fin.ext eq : y=x) ▸ mem

theorem hit_of_mem (s : List Profile) (x : Profile) (h : x∈s) :
    (profileMask s).testBit x.val=true := by
  induction s with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst y
      simp [profileMask,unionMask,Nat.testBit_or]
    · change ((2^y.val) ||| profileMask ys).testBit x.val=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih mem)

theorem mem_of_adjacent (s : List Edge) (x : Profile) (c : Fin 4)
    (h : (adjacencyMask s c).testBit x.val=true) : ⟨x,c⟩ ∈ s := by
  obtain ⟨e,mem,bit⟩ := hit_of_union _ s x.val h
  by_cases shade : e.shade=c
  · have dst : e.dst.val=x.val := of_decide_eq_true (by
      simpa only [if_pos shade,Nat.testBit_two_pow] using bit)
    have ee : e=⟨x,c⟩ := by cases e; cases Fin.ext dst; cases shade; rfl
    exact ee ▸ mem
  · simp only [if_neg shade,Nat.zero_testBit,Bool.false_eq_true] at bit

/-- One exact integer equality plus the positive list excludes every
other site/profile, using either 4096-bit or restricted live domains. -/
theorem covered {α : Type} (region : α → Nat) (refs : List α) (domain positive y : Nat)
    (eq : domain &&& (positive ||| unionMask region refs) = domain)
    (live : domain.testBit y = true) :
    positive.testBit y=true ∨ ∃ r ∈ refs, (region r).testBit y=true := by
  have bit := congrArg (fun m : Nat => m.testBit y) eq
  change (domain &&& (positive ||| unionMask region refs)).testBit y = domain.testBit y at bit
  rw [Nat.testBit_and,Nat.testBit_or,live] at bit
  have either : positive.testBit y=true ∨ (unionMask region refs).testBit y=true :=
    by simpa only [Bool.true_and,Bool.or_eq_true] using bit
  exact either.elim Or.inl (fun b => Or.inr (hit_of_union region refs y b))

end Erdos132.Coverage.ProjectionRow
#print axioms Erdos132.Coverage.ProjectionRow.mem_of_profile
#print axioms Erdos132.Coverage.ProjectionRow.mem_of_adjacent
#print axioms Erdos132.Coverage.ProjectionRow.covered
