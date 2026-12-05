import TerminalCounting

namespace Ramsey552.GadgetCardinality
open Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.TerminalCounting

noncomputable def num {A : Type} (xs : List A) (p : A → Prop) : Nat := by
  classical
  exact sumOn xs (fun x => if p x then 1 else 0)

noncomputable def weighted {A : Type} (xs : List A) (p : A → Prop) (f : A → Nat) : Nat := by
  classical
  exact sumOn xs (fun x => if p x then f x else 0)

theorem sumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a)=sumOn xs f+sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih];omega

theorem selectLength {A : Type} (xs : List A) (p : A → Prop) [DecidablePred p] :
    (select p xs).length=num xs p := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [select,num,sumOn,h,ih,num] <;> omega

theorem sieve {A : Type} (xs : List A) (p q : A → Prop) [DecidablePred p] (sub : ∀ x, q x → p x) :
    num (select p xs) (fun y=>q y.val) = num xs q := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · rw [show select p (x::xs) = ⟨x,h⟩::select p xs by simp [select,h]]
      change (if q x then 1 else 0)+num (select p xs) (fun y=>q y.val) =
        (if q x then 1 else 0)+num xs q
      rw [ih]
    · have nx : ¬q x := fun hq => h (sub x hq)
      rw [show select p (x::xs)=select p xs by simp [select,h],ih]
      simp [num,sumOn,nx]

theorem splitCount {A : Type} (xs : List A) (p : A → Prop) :
    num xs p + num xs (fun x => ¬p x)=xs.length := by
  classical
  unfold num
  rw [← sumAdd,← ones xs]
  apply sumCongr
  intro a _;by_cases h:p a <;> simp [h]

theorem numCongr {A : Type} (xs : List A) (p q : A → Prop) (eq : ∀x,p x ↔ q x) :
    num xs p=num xs q := by
  classical
  unfold num
  apply sumCongr
  intro x _; simp only [eq]

theorem popNum {A I : Type} [DecidableEq I] (xs : List A) (o : A → I) (i : I) :
    pop o i xs=num xs (fun x=>o x=i) := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [num,sumOn,pop,ih,num]

/-- Grouping incidence counts at their original vertex preserves every
selected total. The index enumeration may include vertices of degree zero. -/
theorem ownerSum {A I : Type} [DecidableEq I] (is : Enumeration I) (xs : List A) (o : A → I)
    (p : I → Prop) :
    weighted is.elems p (fun i=>pop o i xs)=num xs (fun x=>p (o x)) := by
  classical
  induction xs with
  | nil =>
    change sumOn is.elems (fun i=>if p i then 0 else 0)=0
    simpa using sumZero is.elems
  | cons a xs ih =>
    let d := if p (o a) then 1 else 0
    have entry (i : I) : (if p i then pop o i (a::xs) else 0) =
        (if i=o a then d else 0)+(if p i then pop o i xs else 0) := by
      by_cases e : i=o a
      · subst i; by_cases h:p (o a) <;> simp [pop,d,h]
      · by_cases h:p i <;> simp [pop,d,e,Ne.symm e,h]
    unfold weighted at *
    rw [sumCongr is.elems _ _ (fun i _=>entry i),sumAdd,marker _ _ _ is.nodup,ih]
    simp [num,sumOn,d,is.covers]

theorem weightedSum {A : Type} (xs : List A) (p : A → Prop) (f g h : A → Nat)
    (eq : ∀ x, f x+g x=h x) : weighted xs p f+weighted xs p g=weighted xs p h := by
  classical
  unfold weighted
  rw [← sumAdd]
  apply sumCongr
  intro x _
  by_cases z:p x <;> simp [z,eq]

def tokens {P Q : Type} (ps : Enumeration P) (qs : Enumeration Q) : Enumeration (Sum P Q) where
  elems := ps.elems.map Sum.inl ++ qs.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (ps.nodup.imp (fun {a b} ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (qs.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  covers := by intro i; cases i <;> simp [ps.covers,qs.covers]

private theorem appendNum {A : Type} (xs ys : List A) (p : A → Prop) :
    num (xs++ys) p=num xs p+num ys p := by
  classical
  induction xs with
  | nil => simp [num,sumOn]
  | cons a xs ih =>
    change _ + num (xs++ys) p = (_ + num xs p) + num ys p
    rw [ih];omega

private theorem mapNum {A B : Type} (xs : List A) (f : A → B) (p : B → Prop) :
    num (xs.map f) p = num xs (fun a=>p (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    classical
    change _ + num (xs.map f) p = _ + num xs (fun a=>p (f a))
    rw [ih]

theorem tokenCount {P Q : Type} (ps : Enumeration P) (qs : Enumeration Q) (p : Sum P Q→Prop) :
    num (tokens ps qs).elems p=num ps.elems (fun a=>p (.inl a))+num qs.elems (fun b=>p (.inr b)) := by
  rw [tokens,appendNum,mapNum,mapNum]

#print axioms selectLength
#print axioms ownerSum
#print axioms tokenCount
end Ramsey552.GadgetCardinality
