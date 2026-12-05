import CountInvariance

namespace Ramsey552.CanonicalCount
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance

private def uniqueList {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a::xs => if a ∈ xs then uniqueList xs else a::uniqueList xs

private theorem memUnique {A : Type} [DecidableEq A] (a : A) (xs : List A) :
    a ∈ uniqueList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp [uniqueList,hx,ih]; grind
    · simp [uniqueList,hx,ih]

private theorem uniqueUnique {A : Type} [DecidableEq A] (xs : List A) :
    (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    by_cases ha : a ∈ xs <;> simp [uniqueList,ha,ih,memUnique]

def imageEnum {A B : Type} [DecidableEq B] (vs : Enumeration A) (f : A → B)
    (onto : ∀ b, ∃ a, f a=b) : Enumeration B where
  elems := uniqueList (vs.elems.map f)
  nodup := uniqueUnique _
  covers := by
    intro b
    obtain ⟨a,h⟩ := onto b
    exact (memUnique _ _).mpr (List.mem_map.mpr ⟨a,vs.covers a,h⟩)

def select {A : Type} (p : A → Prop) [DecidablePred p] : List A → List {a // p a}
  | [] => []
  | a::xs => if h : p a then ⟨a,h⟩::select p xs else select p xs

private theorem memSelect {A : Type} (p : A → Prop) [DecidablePred p] (a : {a // p a}) (xs : List A) :
    a ∈ select p xs ↔ a.val ∈ xs := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    by_cases h : p x
    · simp [select,h,ih,Subtype.ext_iff]
    · simp [select,h,ih]; intro e; subst_vars; exact False.elim (h a.property)

private theorem uniqueSelect {A : Type} (p : A → Prop) [DecidablePred p] (xs : List A)
    (h : xs.Nodup) : (select p xs).Nodup := by
  induction xs with
  | nil => simp [select]
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    by_cases e : p a <;> simp [select,e,memSelect,ha,ih hs]

def subtypeEnum {A : Type} (vs : Enumeration A) (p : A → Prop) [DecidablePred p] : Enumeration {a // p a} where
  elems := select p vs.elems
  nodup := uniqueSelect p _ vs.nodup
  covers := fun a => (memSelect p a _).mpr (vs.covers a.val)

def mapEnum {A B : Type} (vs : Enumeration A) (f : A → B)
    (inj : ∀ u v, f u=f v → u=v) (surj : ∀ b, ∃ a, f a=b) : Enumeration B where
  elems := vs.elems.map f
  nodup := List.pairwise_map.mpr (vs.nodup.imp (fun {a b} e h => e (inj a b h)))
  covers := by intro b; obtain ⟨a,h⟩ := surj b; exact List.mem_map.mpr ⟨a,vs.covers a,h⟩

def optionEnum {A : Type} (xs : Enumeration A) : Enumeration (Option A) where
  elems := none::xs.elems.map some
  nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp,List.pairwise_map.mpr (xs.nodup.imp (fun {a b} ne eq => ne (Option.some.inj eq)))⟩
  covers := by intro x; cases x <;> simp [xs.covers]

def twoEnum {J : Type} (js : Enumeration J) : Enumeration (Sum Bool J) where
  elems := [.inl false,.inl true] ++ js.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨by simp,List.pairwise_map.mpr (js.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    rcases List.mem_map.mp hb with ⟨j,_,rfl⟩
    simp at ha
    rcases ha with rfl | rfl <;> cases eq
  covers := by
    intro x
    cases x with
    | inl b => cases b <;> simp
    | inr j => simp [js.covers]

private theorem append {V : Type} {E : V → V → Prop} {a b c : V} (h : Walk E a b) (j : Walk E b c) :
    Walk E a c := by
  induction j with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem reverse {V : Type} {E : V → V → Prop} (symm : ∀ x y, E x y → E y x)
    {a b : V} (w : Walk E a b) : Walk E b a := by
  induction w with
  | refl => exact .refl _
  | tail h e ih => exact append (.tail (.refl _) (symm _ _ e)) ih

def pathSetoid {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x) : Setoid V :=
  ⟨Walk E,⟨Walk.refl,reverse symm,append⟩⟩

def canonicalCode {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x) :
    Coding V (Quotient (pathSetoid E symm)) E where
  owner := Quotient.mk _
  correct := fun _ _ => ⟨fun h => Quotient.sound (s:=pathSetoid E symm) h,fun h => Quotient.exact h⟩

noncomputable def canonicalLabels {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x)
    (vs : Enumeration V) : Enumeration (Quotient (pathSetoid E symm)) := by
  classical
  exact imageEnum vs (Quotient.mk _) (Quotient.ind (fun v => ⟨v,rfl⟩))

/-- Number of odd connected components, using the quotient by actual
finite-path reachability. Includes the empty graph. -/
noncomputable def odd {V : Type} (E : V → V → Prop) (symm : ∀ x y, E x y → E y x)
    (vs : Enumeration V) : Nat := by
  classical
  exact codedOdd (canonicalCode E symm) vs.elems (canonicalLabels E symm vs).elems

theorem agrees {V I : Type} [DecidableEq I] {E : V → V → Prop} (symm : ∀ x y, E x y → E y x)
    (vs ws : Enumeration V) (P : Coding V I E) (is : Enumeration I) :
    odd E symm vs = codedOdd P ws.elems is.elems := by
  classical
  exact countInvariant (canonicalCode E symm) P vs ws (canonicalLabels E symm vs) is

#print axioms canonicalCode
#print axioms agrees
end Ramsey552.CanonicalCount
