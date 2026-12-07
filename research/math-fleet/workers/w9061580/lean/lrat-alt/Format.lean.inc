namespace Fleet107

def keepRows : Nat → List Clause → List Clause
  | _, [] => []
  | bits, c :: cs =>
    if bits % 2 = 1 then c :: keepRows (bits >>> 1) cs
    else keepRows (bits >>> 1) cs

theorem mem_keepRows {c : Clause} (m : Nat) (rows : List Clause)
    (h : c ∈ keepRows m rows) : c ∈ rows := by
  induction rows generalizing m with
  | nil => simp [keepRows] at h
  | cons head tail ih =>
    unfold keepRows at h
    split at h
    · rcases List.mem_cons.mp h with eq | hm
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (ih _ hm))
    · exact List.mem_cons.mpr (Or.inr (ih _ h))

def rowLits (n : Nat) (c : Clause) : List Int :=
  (List.range n).foldr (fun j xs =>
    let key := j + 1
    let negs := if c.neg.testBit key then -(Int.ofNat key) :: xs else xs
    if c.pos.testBit key then Int.ofNat key :: negs else negs) []

def lratLine (xs : List Int) : String :=
  String.intercalate (String.singleton ' ') (xs.map toString)

def cnfInput (n : Nat) (rows : List Clause) : String :=
  let header := String.ofList ['p', ' ', 'c', 'n', 'f', ' '] ++ toString n ++
    String.singleton ' ' ++ toString rows.length
  String.intercalate (String.singleton '\n')
    (header :: rows.map (fun c => lratLine (rowLits n c ++ [0])))

def lratInput (n : Nat) (d : Array Nat) (blocks : List (List Nat))
    (rows : List Clause) : String := Id.run do
  let mut db := (taut :: rows).toArray
  let mut lines : Array String := #[]
  for block in blocks do
    for x in block do
      let s := numStep d x
      let newRow := (withParents db (readClause db s.first) s.rest).both s.weaken
      let hints := (s.first :: s.rest).reverse.map Int.ofNat
      lines := lines.push (lratLine (Int.ofNat db.size :: rowLits n newRow ++ 0 :: hints ++ [0]))
      db := db.push newRow
  return String.intercalate (String.singleton '\n') lines.toList

def asBits : List Sat.Literal → Clause
  | [] => empty
  | .pos n :: ls => let t := asBits ls; ⟨t.pos ||| 2^(n+1), t.neg⟩
  | .neg n :: ls => let t := asBits ls; ⟨t.pos, t.neg ||| 2^(n+1)⟩

def asVal (v : Nat → Bool) : Sat.Valuation := fun n => v (n+1) = true

theorem sat_of_bits (v : Nat → Bool) :
    ∀ (cs : List Sat.Literal), (asBits cs).Holds v → (asVal v).satisfies cs
  | [], h => (no_empty h).elim
  | l :: ls, h => by
    intro falseLit
    apply sat_of_bits v ls
    obtain ⟨j, hj⟩ := h
    cases l with
    | pos n =>
      rcases hj with ⟨p, t⟩ | ⟨p, t⟩
      · by_cases eq : j = n + 1
        · subst j
          exact False.elim (falseLit t)
        · exact ⟨j, Or.inl ⟨by simpa [asBits, Nat.testBit_or, Nat.testBit_two_pow, Ne.symm eq] using p, t⟩⟩
      · exact ⟨j, Or.inr ⟨p, t⟩⟩
    | neg n =>
      rcases hj with ⟨p, t⟩ | ⟨p, t⟩
      · exact ⟨j, Or.inl ⟨p, t⟩⟩
      · by_cases eq : j = n + 1
        · subst j
          have hit : v (n+1) = true := falseLit
          simp [t] at hit
        · exact ⟨j, Or.inr ⟨by simpa [asBits, Nat.testBit_or, Nat.testBit_two_pow, Ne.symm eq] using p, t⟩⟩

theorem refute_of_lrat (f : Sat.Fmla) (pf : f.proof []) (m : Nat) (db : Array Clause)
    (agree : f.map asBits = keepRows m db.toList) (v : Nat → Bool) (h : Valid v db) : False := by
  apply pf (asVal v)
  constructor
  intro c hc
  apply sat_of_bits
  have hm : asBits c ∈ f.map asBits := List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [agree] at hm
  exact h _ (by simpa using mem_keepRows m db.toList hm)

end Fleet107
