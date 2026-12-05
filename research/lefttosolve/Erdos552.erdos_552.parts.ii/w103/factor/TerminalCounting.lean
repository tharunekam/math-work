import CountIsomorphism

namespace Ramsey552.TerminalCounting
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.CanonicalCount

theorem sumCongr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a=g a) : sumOn xs f=sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn,sumOn,h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sumZero {A : Type} (xs : List A) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]

private theorem sumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a)=sumOn xs f+sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih];omega

private theorem swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun a => sumOn ys (f a))=sumOn ys (fun b => sumOn xs (fun a=>f a b)) := by
  induction xs with
  | nil => simp [sumOn,sumZero]
  | cons x xs ih => simp only [sumOn,sumAdd,ih]

theorem marker {A : Type} [DecidableEq A] (xs : List A) (x : A) (c : Nat) (nd : xs.Nodup) :
    sumOn xs (fun a => if a=x then c else 0) = if x∈xs then c else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons a as ih =>
    obtain ⟨no,ua⟩ := List.nodup_cons.mp nd
    by_cases eq : a=x
    · subst x; simp [sumOn,ih ua,no]
    · simp [sumOn,ih ua,eq,Ne.symm eq]

theorem ones {A : Type} (xs : List A) : sumOn xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumOn,ih,Nat.add_comm]

private theorem popsum {V I : Type} [DecidableEq I] (o : V → I) (i : I) (xs : List V) :
    pop o i xs = sumOn xs (fun x => if o x=i then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [pop,sumOn,ih]

/-- Recover the actual population of a class from an explicit, complete,
duplicate-free list of its members. -/
theorem fibreLength {V I : Type} [DecidableEq I] (o : V → I) (i : I) (xs : Enumeration V)
    (members : List V) (uniq : members.Nodup) (correct : ∀ v, v∈members ↔ o v=i) :
    pop o i xs.elems=members.length := by
  classical
  let pair := fun a b : V => if b=a then 1 else 0
  have row (a : V) : sumOn members (pair a) = if o a=i then 1 else 0 := by
    simpa only [pair,correct] using marker members a 1 uniq
  have column (b : V) : sumOn xs.elems (fun a => pair a b) = 1 := by
    have eq (a : V) : pair a b = if a=b then 1 else 0 := by simp [pair,eq_comm]
    rw [sumCongr xs.elems _ _ (fun a _ => eq a),marker _ _ _ xs.nodup]
    simp [xs.covers]
  rw [popsum,← ones members]
  exact (sumCongr xs.elems _ _ (fun a _ => (row a).symm)).trans
    ((swap xs.elems members pair).trans (sumCongr members _ _ (fun b _ => column b)))

/-- An injection may omit indices with weight zero. Weighted sums on the
source and target finite enumerations then agree exactly. -/
theorem sumImage {I J : Type} (is : Enumeration I) (js : Enumeration J) (f : I → J)
    (inj : ∀ a b, f a=f b → a=b) (w : J → Nat)
    (support : ∀ y, (¬∃ x, f x=y) → w y=0) :
    sumOn js.elems w = sumOn is.elems (fun x => w (f x)) := by
  classical
  let pair := fun x y => if y=f x then w y else 0
  have row (x : I) : sumOn js.elems (pair x)=w (f x) := by
    have eq (y : J) : pair x y = if y=f x then w (f x) else 0 := by
      by_cases e : y=f x <;> simp [pair,e]
    rw [sumCongr js.elems _ _ (fun y _ => eq y),marker _ _ _ js.nodup]
    simp [js.covers]
  have col (y : J) : sumOn is.elems (fun x=>pair x y)=w y := by
    by_cases hy : ∃a, f a=y
    · obtain ⟨a,eq⟩ := hy
      have cmp (x : I) : pair x y = if x=a then w y else 0 := by
        by_cases h : x=a
        · subst x;simp [pair,eq]
        · have ne : y≠f x := fun e => h (inj x a (e.symm.trans eq.symm))
          simp [pair,ne,h]
      rw [sumCongr is.elems _ _ (fun x _ => cmp x),marker _ _ _ is.nodup]
      simp [is.covers]
    · have z := support y hy
      rw [sumCongr is.elems _ (fun _=>0) (fun x _ => by simp [pair,z]),sumZero,z]
  exact (sumCongr js.elems _ _ (fun j _ => (col j).symm)).trans
    ((swap is.elems js.elems pair).symm.trans (sumCongr is.elems _ _ (fun i _ => row i)))

theorem codedSum {V I : Type} [DecidableEq I] {E : V → V → Prop}
    (C : Coding V I E) (xs : List V) (is : List I) :
    codedOdd C xs is = sumOn is (fun i => pop C.owner i xs%2) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change pop C.owner i xs%2 + codedOdd C xs is = _
    simp [sumOn,ih]

#print axioms fibreLength
#print axioms sumImage
end Ramsey552.TerminalCounting
