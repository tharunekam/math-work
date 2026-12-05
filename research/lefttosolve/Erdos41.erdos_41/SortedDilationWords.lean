module
prelude
public import Init

@[expose] public section
namespace Erdos41.SortedDilationWords

/-- Letters are outermost first. -/
def eval {α : Type u} {r : Nat} (f : Fin r → α → α) : List (Fin r) → α → α
  | [], a => a
  | i::w, a => f i (eval f w a)

/-- A word sorted by its generator index, with the given lower bound. -/
def sortedFrom {r : Nat} : Nat → List (Fin r) → Prop
  | _, [] => True
  | lo, i::w => lo ≤ i.val ∧ sortedFrom i.val w

private theorem insert {α : Type u} {r : Nat} {f : Fin r → α → α} {seeds : α → Prop}
    (bad : ∀ i j a, f i (f j a) ≠ f j (f i a) → seeds (f i (f j a)))
    (a : α) (ha : seeds a) (w : List (Fin r)) (lo : Nat) (i : Fin r)
    (hi : lo≤i.val) (hw : sortedFrom lo w) :
    ∃ b v, seeds b ∧ sortedFrom lo v ∧ v.length≤w.length+1 ∧
      eval f v b=f i (eval f w a) := by
  induction w generalizing lo with
  | nil => exact ⟨a,[i],ha,⟨hi,trivial⟩,by simp,rfl⟩
  | cons j w ih =>
    obtain ⟨hj,ht⟩ := hw
    by_cases before : i.val≤j.val
    · exact ⟨a,i::j::w,ha,⟨hi,before,ht⟩,by simp,rfl⟩
    · by_cases commute : f i (f j (eval f w a))=f j (f i (eval f w a))
      · obtain ⟨b,v,hb,hv,hl,he⟩ := ih j.val (by omega) ht
        exact ⟨b,j::v,hb,⟨hj,hv⟩,by simp only [List.length_cons]; omega,
          (congrArg (f j) he).trans commute.symm⟩
      · exact ⟨f i (f j (eval f w a)),[],bad i j _ commute,trivial,by simp,rfl⟩

/-- A commutation failure can be taken as a fresh seed. Every orbit point then
has a sorted-word representation of no greater length, without requiring any
map to be injective. -/
theorem normalize {α : Type u} {r : Nat} {f : Fin r → α → α} {seeds : α → Prop}
    (bad : ∀ i j a, f i (f j a) ≠ f j (f i a) → seeds (f i (f j a)))
    (a : α) (ha : seeds a) (w : List (Fin r)) :
    ∃ b v, seeds b ∧ sortedFrom 0 v ∧ v.length≤w.length ∧ eval f v b=eval f w a := by
  induction w with
  | nil => exact ⟨a,[],ha,trivial,by simp,rfl⟩
  | cons i w ih =>
    obtain ⟨b,v,hb,hv,hl,he⟩ := ih
    obtain ⟨c,t,hc,ht,hm,htv⟩ := insert bad b hb v 0 i (Nat.zero_le _) hv
    exact ⟨c,t,hc,ht,by simp only [List.length_cons]; omega,htv.trans (congrArg (f i) he)⟩

end Erdos41.SortedDilationWords
#print axioms Erdos41.SortedDilationWords.normalize
