import FiniteRestore

namespace Ramsey552.CountInvariance
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore

def sumOn {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | a::xs, f => f a + sumOn xs f

private theorem sumCongr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a=g a) : sumOn xs f=sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn,sumOn,h x (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem sumZero {A : Type} (xs : List A) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumOn,ih]

private theorem sumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOn xs (fun a => f a+g a) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]; omega

private theorem swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) = sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn,sumZero]
  | cons x xs ih => simp only [sumOn,sumAdd,ih]

private theorem indicator {A : Type} [DecidableEq A] (xs : List A) (z : A) (n : Nat)
    (h : xs.Nodup) : sumOn xs (fun a => if a=z then n else 0) =
      if z ∈ xs then n else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    obtain ⟨na,uniq⟩ := List.nodup_cons.mp h
    by_cases eq : a=z
    · subst z; simp [sumOn,ih uniq,na]
    · simp [sumOn,ih uniq,eq,Ne.symm eq]

/-- Summation is independent of the chosen duplicate-free enumeration of
the same finite type. -/
theorem enumerationSum {A : Type} (xs ys : Enumeration A) (f : A → Nat) :
    sumOn xs.elems f = sumOn ys.elems f := by
  classical
  let pair := fun a b : A => if b=a then f a else 0
  have row (a : A) : sumOn ys.elems (pair a) = f a := by
    simpa [pair,ys.covers] using indicator ys.elems a (f a) ys.nodup
  have col (b : A) : sumOn xs.elems (fun a => pair a b)=f b := by
    have cmp (a : A) : pair a b = if a=b then f b else 0 := by
      by_cases e : a=b <;> simp [pair,e,Ne.symm]
    rw [sumCongr xs.elems _ _ (fun a _ => cmp a),indicator _ _ _ xs.nodup]
    simp [xs.covers]
  exact (sumCongr xs.elems _ _ (fun a _ => (row a).symm)).trans
    ((swap xs.elems ys.elems pair).trans (sumCongr ys.elems _ _ (fun b _ => col b)))

private theorem popAsSum {V I : Type} [DecidableEq I] (o : V → I) (i : I) (vs : List V) :
    pop o i vs = sumOn vs (fun x => if o x=i then 1 else 0) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [pop,sumOn,ih]

private theorem parities {V I : Type} [DecidableEq I] (o : V → I) (vs : List V) (is : List I) :
    oddCount (is.map (fun i => pop o i vs)) = sumOn is (fun i => pop o i vs%2) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [oddCount,sumOn,ih]

private theorem popEmpty {V I : Type} [DecidableEq I] (o : V → I) (i : I) (vs : List V)
    (h : ¬∃ x ∈ vs, o x=i) : pop o i vs=0 := by
  rw [popAsSum,sumCongr vs _ (fun _ => 0) (fun a ha => by
    have ne : o a ≠ i := fun eq => h ⟨a,ha,eq⟩
    simp [ne]),sumZero]

private theorem equalPop {V I J : Type} [DecidableEq I] [DecidableEq J]
    (o : V → I) (p : V → J) (vs : List V) (r : V)
    (agree : ∀ u v, o u=o v ↔ p u=p v) : pop o (o r) vs = pop p (p r) vs := by
  rw [popAsSum,popAsSum]
  apply sumCongr
  intro a _
  by_cases eq : o a=o r
  · simp [eq,(agree a r).mp eq]
  · have ne : p a ≠ p r := fun h => eq ((agree a r).mpr h)
    simp [eq,ne]

/-- Any two correct labelings of the same equivalence classes give the
same number of odd classes. The sum includes all labels, permits vacant
labels, and uses exact class populations from the supplied vertex list. -/
theorem labelInvariant {V I J : Type} [DecidableEq I] [DecidableEq J]
    (o : V → I) (p : V → J) (vs : List V) (is : Enumeration I) (js : Enumeration J)
    (agree : ∀ x y, o x=o y ↔ p x=p y) :
    oddCount (is.elems.map (fun i => pop o i vs)) =
      oddCount (js.elems.map (fun j => pop p j vs)) := by
  classical
  let common := fun i j => ∃ x ∈ vs, o x=i ∧ p x=j
  let pair := fun i j => if common i j then pop o i vs%2 else 0
  have row (i : I) : sumOn js.elems (pair i) = pop o i vs%2 := by
    by_cases nr : ∃ x ∈ vs, o x=i
    · obtain ⟨r,hr,ir⟩ := nr
      have eq (j : J) : common i j ↔ j=p r := by
        constructor
        · rintro ⟨x,_,hx,px⟩
          exact px.symm.trans ((agree x r).mp (hx.trans ir.symm))
        · rintro rfl; exact ⟨r,hr,ir,rfl⟩
      rw [sumCongr js.elems _ (fun j => if j=p r then pop o i vs%2 else 0)
        (fun j _ => by simp only [pair,eq]),indicator _ _ _ js.nodup]
      simp [js.covers]
    · have empty := popEmpty o i vs nr
      rw [sumCongr js.elems _ (fun _ => 0) (fun j _ => by simp [pair,empty]),sumZero,empty]
  have col (j : J) : sumOn is.elems (fun i => pair i j) = pop p j vs%2 := by
    by_cases nr : ∃ x ∈ vs, p x=j
    · obtain ⟨r,hr,jr⟩ := nr
      have eq (i : I) : common i j ↔ i=o r := by
        constructor
        · rintro ⟨x,_,ox,hx⟩
          exact ox.symm.trans ((agree x r).mpr (hx.trans jr.symm))
        · rintro rfl; exact ⟨r,hr,rfl,jr⟩
      have count : pop o (o r) vs = pop p j vs := jr ▸ equalPop o p vs r agree
      have entry (i : I) : pair i j = if i=o r then pop p j vs%2 else 0 := by
        by_cases e : i=o r
        · subst i; simp [pair,eq,count]
        · simp [pair,eq,e]
      rw [sumCongr is.elems _ _ (fun i _ => entry i),indicator _ _ _ is.nodup]
      simp [is.covers]
    · have no (i : I) : ¬common i j := by
        rintro ⟨x,hx,_,px⟩; exact nr ⟨x,hx,px⟩
      rw [sumCongr is.elems _ (fun _ => 0) (fun i _ => by simp [pair,no]),sumZero,popEmpty p j vs nr]
  rw [parities,parities]
  exact (sumCongr is.elems _ _ (fun i _ => (row i).symm)).trans
    ((swap is.elems js.elems pair).trans (sumCongr js.elems _ _ (fun j _ => col j)))

/-- Invariance for genuine finite graph components, including simultaneous
changes to the vertex order and component identifiers. -/
theorem countInvariant {V I J : Type} [DecidableEq I] [DecidableEq J] {E : V → V → Prop}
    (C : Coding V I E) (D : Coding V J E) (xs ys : Enumeration V)
    (is : Enumeration I) (js : Enumeration J) :
    codedOdd C xs.elems is.elems = codedOdd D ys.elems js.elems := by
  unfold codedOdd
  have ren := labelInvariant C.owner D.owner xs.elems is js
    (fun x y => (C.correct x y).symm.trans (D.correct x y))
  rw [ren,parities,parities]
  apply sumCongr
  intro j _
  rw [popAsSum,popAsSum,enumerationSum xs ys]

#print axioms enumerationSum
#print axioms labelInvariant
#print axioms countInvariant
end Ramsey552.CountInvariance
