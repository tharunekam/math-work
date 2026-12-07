namespace Fleet107

private def rowAt : List Clause → Nat → Clause
  | [], _ => taut
  | c :: _, 0 => c
  | _ :: cs, i + 1 => rowAt cs i

private theorem rowAt_holds {v} (cs : List Clause) (h : ClausesHold v cs) (i : Nat) :
    (rowAt cs i).Holds v := by
  induction cs generalizing i with
  | nil => exact holds_taut v
  | cons c cs ih =>
    cases i with
    | zero => exact h c (List.Mem.head _)
    | succ i => exact ih (fun x hx => h x (List.Mem.tail _ hx)) i

private structure Archive where
  nextId : Nat
  read : Nat → Clause
  sound : ∀ v, Valid v base → ∀ i, (read i).Holds v

private def initialArchive (depth first : Nat)
    (t : { t : ClauseTree // t = (treeBuild depth base.toList).1 }) : Archive where
  nextId := first
  read := treeRead t.val
  sound := by
    intro v hv i
    apply treeRead_holds
    rw [t.property]
    exact (treeBuild_valid depth base.toList (fun c hc => hv c (Array.mem_def.mpr hc))).1

private def archiveRead (a : Archive) (n : Nat) (rs : List Clause) (i : Nat) :=
  if i < a.nextId then a.read i else rowAt rs (n - 1 - i)

private theorem archiveRead_holds {v} (a : Archive) (n : Nat) (rs : List Clause)
    (h : Valid v base) (hr : ClausesHold v rs) (i : Nat) : (archiveRead a n rs i).Holds v := by
  unfold archiveRead
  split
  · exact a.sound v h i
  · exact rowAt_holds rs hr _

private def rowParents (get : Nat → Clause) : List Nat → Clause → Clause
  | [], c => c
  | i :: is, c => rowParents get is (c.resolve (get i))

private theorem rowParents_holds {v} {get : Nat → Clause} (hg : ∀ i, (get i).Holds v)
    (is : List Nat) (c : Clause) (hc : c.Holds v) : (rowParents get is c).Holds v := by
  induction is generalizing c with
  | nil => exact hc
  | cons i is ih => exact ih _ (Clause.holds_resolve hc (hg i))

private def deriveRow (get : Nat → Clause) (s : Step) : Clause :=
  (rowParents get s.rest (get s.first)).both s.weaken

private theorem deriveRow_holds {v} {get : Nat → Clause} (hg : ∀ i, (get i).Holds v)
    (s : Step) : (deriveRow get s).Holds v :=
  Clause.holds_both_left _ (rowParents_holds hg _ _ (hg s.first))

private def batchRows (d : Array Nat) (a : Archive) : List Nat → Nat → List Clause → List Clause
  | [], _, rs => rs
  | x :: xs, n, rs =>
    batchRows d a xs (n + 1) (deriveRow (archiveRead a n rs) (numStep d x) :: rs)

private theorem batchRows_hold {v} (d : Array Nat) (a : Archive) (h : Valid v base)
    (xs : List Nat) (n : Nat) (rs : List Clause) (hr : ClausesHold v rs) :
    ClausesHold v (batchRows d a xs n rs) := by
  induction xs generalizing n rs with
  | nil => exact hr
  | cons x xs ih =>
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with eq | old
    · subst c
      exact deriveRow_holds (archiveRead_holds a n rs h hr) _
    · exact hr c old

private def extendArchive (d : Array Nat) (a : Archive) (xs : List Nat)
    (rows : { rs : List Clause // rs = batchRows d a xs a.nextId [] }) : Archive where
  nextId := a.nextId + xs.length
  read := archiveRead a (a.nextId + xs.length) rows.val
  sound := by
    intro v h i
    apply archiveRead_holds a _ _ h
    rw [rows.property]
    apply batchRows_hold d a h
    intro c hc
    cases hc

end Fleet107
