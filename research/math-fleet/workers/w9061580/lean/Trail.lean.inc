private inductive Trail (d : Array Nat) (a : Archive) : List Nat → Nat → List Clause → List Clause → Prop where
  | nil {n rs} : Trail d a [] n rs rs
  | step {x xs n rs c out}
      (row : c = deriveRow (archiveRead a n rs) (numStep d x))
      (tail : Trail d a xs (n+1) (c :: rs) out) : Trail d a (x :: xs) n rs out

private theorem Trail.sound {v} (h : ∀ j, (indexClause j).Holds v)
    {d a xs n rs out} (t : Trail d a xs n rs out) : AllRows v rs → AllRows v out := by
  induction t with
  | nil => exact fun hr => hr
  | @step x xs n rs c out row tail ih =>
    intro hr
    apply ih
    intro z hz
    rcases List.mem_cons.mp hz with eq | old
    · subst z
      rw [row]
      exact deriveRow_holds (archiveRead_holds a n rs h hr) _
    · exact hr z old

private def extendArchive (d : Array Nat) (a : Archive) (n : Nat) (xs : List Nat)
    (rows : { rs : List Clause // Trail d a xs a.nextId [] rs }) : Archive where
  nextId := n
  read := archiveRead a n rows.val
  sound := by
    intro v h i
    apply archiveRead_holds a _ _ h
    apply rows.property.sound h
    intro c hc
    cases hc
