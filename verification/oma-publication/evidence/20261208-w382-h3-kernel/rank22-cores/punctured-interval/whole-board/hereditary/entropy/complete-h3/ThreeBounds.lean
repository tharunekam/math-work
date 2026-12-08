module
prelude
public import Lean
public section

namespace OMA.Erdos142.Omission

/-- Count the physically missing sites on a list of possible omissions. -/
def weight (missing : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if missing x then 1 else 0) + weight missing xs

def Needs (missing : Nat → Bool) (xs : List Nat) : Prop :=
  ∃ x ∈ xs, missing x = true

theorem positive_of_witness {missing : Nat → Bool} {xs : List Nat}
    (h : Needs missing xs) : 0 < weight missing xs := by
  obtain ⟨x, hx, on⟩ := h
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | later
    · subst y
      simp [weight, on]
    · have tail := ih later
      simp only [weight]
      omega

/-- Separate a potential missing set into a row and its complement. -/
theorem split_weight (missing member : Nat → Bool) (xs : List Nat) :
    weight missing xs = weight missing (xs.filter member) +
      weight missing (xs.filter (fun j => !(member j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hit : member x <;> simp [List.filter_cons, hit, weight, ih] <;> omega

/-- A row of required omissions needs a witness even after all other sites
have been fixed as present. -/
theorem project_required {missing : Nat → Bool} {original eligible : List Nat}
    (h : Needs missing original)
    (fixed : ∀ x ∈ original, x ∉ eligible → missing x = false) :
    Needs missing eligible := by
  obtain ⟨x, hx, on⟩ := h
  by_cases possible : x ∈ eligible
  · exact ⟨x, possible, on⟩
  · have off := fixed x hx possible
    rw [off] at on
    contradiction

def rest (xs row : List Nat) : List Nat := xs.filter (fun j => !(row.contains j))

/-- Check that each row consumes only sites which preceding rows did not use. -/
def packed : List Nat → List (List Nat) → Bool
  | _, [] => true
  | xs, row::rows => row.all xs.contains && packed (rest xs row) rows

theorem packing_lower_bound {missing : Nat → Bool} (rows : List (List Nat)) (xs : List Nat)
    (certified : packed xs rows = true)
    (needs : ∀ row ∈ rows, Needs missing row) :
    rows.length ≤ weight missing xs := by
  induction rows generalizing xs with
  | nil => simp
  | cons row rows ih =>
    have both := Bool.and_eq_true.mp certified
    have head := needs row (by simp)
    have tail := ih (rest xs row) both.2 (fun r hr => needs r (by simp [hr]))
    obtain ⟨j, contained, absent⟩ := head
    have inside := List.all_eq_true.mp both.1 j contained
    have inSelected : j ∈ xs.filter row.contains := by
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp inside, List.contains_iff_mem.mpr contained⟩
    have positive := positive_of_witness (xs := xs.filter row.contains) ⟨j, inSelected, absent⟩
    have budget := split_weight missing row.contains xs
    change rows.length ≤ weight missing (xs.filter (fun j => !(row.contains j))) at tail
    simp only [List.length_cons]
    omega

/-- Every branch treats the first missing site of the active row as absent
and all its predecessors as present. -/
def EveryFirst (P : List Nat → Nat → Prop) : List Nat → List Nat → Prop
  | _, [] => True
  | earlier, x::xs => P earlier x ∧ EveryFirst P (x::earlier) xs

theorem first_witness {missing : Nat → Bool} {P : List Nat → Nat → Prop}
    (row earlier : List Nat) (needs : Needs missing row)
    (held : ∀ y ∈ earlier, missing y = false) (checked : EveryFirst P earlier row) :
    ∃ previous x, P previous x ∧ (∀ y ∈ previous, missing y = false) ∧ missing x = true := by
  induction row generalizing earlier with
  | nil => obtain ⟨x, hx, _⟩ := needs; simp at hx
  | cons x xs ih =>
    have children : P earlier x ∧ EveryFirst P (x::earlier) xs := checked
    cases present : missing x with
    | true => exact ⟨earlier, x, children.1, held, present⟩
    | false =>
      obtain ⟨y, hy, on⟩ := needs
      have later : y ∈ xs := by
        rcases List.mem_cons.mp hy with eq | hy'
        · subst y
          rw [present] at on
          contradiction
        · exact hy'
      apply ih (x::earlier) ⟨y, later, on⟩ _ children.2
      intro y hy
      rcases List.mem_cons.mp hy with eq | hy'
      · simpa [eq] using present
      · exact held y hy'

theorem cost_of_omission {missing : Nat → Bool} (xs : List Nat) (x : Nat)
    (available : x ∈ xs) (absent : missing x = true) :
    weight missing (rest xs [x]) + 1 ≤ weight missing xs := by
  have single : x ∈ xs.filter ([x] : List Nat).contains := by
    exact List.mem_filter.mpr ⟨available, by simp⟩
  have one := positive_of_witness (xs := xs.filter ([x] : List Nat).contains) ⟨x, single, absent⟩
  have combined := split_weight missing ([x] : List Nat).contains xs
  unfold rest
  omega

/-- If every first-omission branch requires its residual budget, a further
unit of budget is necessary at their parent. -/
theorem split_lower_bound {missing : Nat → Bool} (xs row : List Nat) (budget : Nat)
    (needs : Needs missing row)
    (children : EveryFirst (fun earlier x =>
      x ∈ xs ∧ ((∀ y ∈ earlier, missing y = false) → missing x = true →
        budget ≤ weight missing (rest xs [x]))) [] row) :
    budget < weight missing xs := by
  obtain ⟨earlier, x, cert, held, absent⟩ := first_witness row [] needs
    (by intro y hy; simp at hy) children
  have localBound := cert.2 held absent
  have cost := cost_of_omission xs x cert.1 absent
  omega

/-- Every physical positive-step four-term progression on a free board
contains a missing site. -/
def Free (s : Nat → Bool) (N : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+3*d<N →
    s a=true → s (a+d)=true → s (a+2*d)=true → s (a+3*d)=true → False

theorem physical_row {s : Nat → Bool} {N : Nat} (free : Free s N)
    (a d : Nat) (step : 0<d) (inside : a+3*d<N) :
    Needs (fun j => !(s j)) [a,a+d,a+2*d,a+3*d] := by
  cases h0 : s a with
  | false => exact ⟨a, by simp, by simp [h0]⟩
  | true =>
    cases h1 : s (a+d) with
    | false => exact ⟨a+d, by simp, by simp [h1]⟩
    | true =>
      cases h2 : s (a+2*d) with
      | false => exact ⟨a+2*d, by simp, by simp [h2]⟩
      | true =>
        cases h3 : s (a+3*d) with
        | false => exact ⟨a+3*d, by simp, by simp [h3]⟩
        | true => exact (free a d step inside h0 h1 h2 h3).elim

end OMA.Erdos142.Omission

#print axioms OMA.Erdos142.Omission.packing_lower_bound
#print axioms OMA.Erdos142.Omission.split_lower_bound
#print axioms OMA.Erdos142.Omission.physical_row

namespace OMA.Erdos142.Omission

abbrev RowDB := Nat → Option (List Nat)

/-- A referenced AP has to be active, and all the places it could still
force an omission on are obtained by removing the sites held present. -/
def visible (lookup : RowDB) (universe held : List Nat) (key : Nat) : Option (List Nat) :=
  match lookup key with
  | none => none
  | some row => if row.all universe.contains then some (rest row held) else none

theorem visible_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (universe held : List Nat) (locked : ∀ x ∈ held, missing x = false)
    (key : Nat) (residual : List Nat) (found : visible lookup universe held key = some residual) :
    Needs missing residual ∧ ∀ x ∈ residual, x ∈ universe := by
  cases readBack : lookup key with
  | none => simp [visible, readBack] at found
  | some row =>
    by_cases active : row.all universe.contains = true
    · have equal : rest row held = residual := by simpa [visible, readBack, active] using found
      subst residual
      constructor
      · apply project_required (required key row readBack)
        intro x hx unavailable
        by_cases hxHeld : x ∈ held
        · exact locked x hxHeld
        · exfalso
          apply unavailable
          apply List.mem_filter.mpr
          exact ⟨hx, by simp [List.contains_iff_mem, hxHeld]⟩
      · intro x hx
        have member := (List.mem_filter.mp hx).1
        exact List.contains_iff_mem.mp (List.all_eq_true.mp active x member)
    · simp [visible, readBack, active] at found

def visibleRows (lookup : RowDB) (universe held : List Nat) :
    List Nat → Option (List (List Nat))
  | [] => some []
  | key::keys =>
    match visible lookup universe held key, visibleRows lookup universe held keys with
    | some row, some rows => some (row::rows)
    | _, _ => none

theorem visibleRows_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (u held : List Nat) (locked : ∀ x ∈ held, missing x = false)
    (keys : List Nat) (rs : List (List Nat)) (accepted : visibleRows lookup u held keys = some rs) :
    ∀ row ∈ rs, Needs missing row := by
  induction keys generalizing rs with
  | nil =>
    have eq : ([] : List (List Nat)) = rs := by simpa [visibleRows] using accepted
    subst rs
    simp
  | cons key keys ih =>
    cases front : visible lookup u held key with
    | none => simp [visibleRows, front] at accepted
    | some r =>
      cases back : visibleRows lookup u held keys with
      | none => simp [visibleRows, front, back] at accepted
      | some tail =>
        have eq : r::tail = rs := by simpa [visibleRows, front, back] using accepted
        subst rs
        intro row hr
        rcases List.mem_cons.mp hr with first | later
        · subst row
          exact (visible_sound lookup required u held locked key r front).1
        · exact ih tail back row later

inductive Tree where
  | enough
  | matching (rows : List Nat)
  | completed (row : Nat)
  | branch (row : Nat) (children : List Tree)

def checkChildren (next : List Nat → List Nat → Nat → Tree → Bool)
    (universe : List Nat) (requiredCount : Nat) :
    List Nat → List Nat → List Tree → Bool
  | _, [], [] => true
  | earlier, x::xs, child::children =>
    next (rest universe [x]) earlier requiredCount child &&
      checkChildren next universe requiredCount (x::earlier) xs children
  | _, _, _ => false

theorem children_sound {missing : Nat → Bool}
    (next : List Nat → List Nat → Nat → Tree → Bool)
    (next_sound : ∀ u held want proof, (∀ x ∈ held, missing x = false) →
      next u held want proof = true → want ≤ weight missing u)
    (u : List Nat) (want : Nat) (row earlier : List Nat) (children : List Tree)
    (subset : ∀ x ∈ row, x ∈ u)
    (accepted : checkChildren next u want earlier row children = true) :
    EveryFirst (fun prior x => x ∈ u ∧ ((∀ y ∈ prior, missing y = false) →
      want ≤ weight missing (rest u [x]))) earlier row := by
  induction row generalizing earlier children with
  | nil => trivial
  | cons x xs ih =>
    cases children with
    | nil => simp [checkChildren] at accepted
    | cons child children =>
      have pair := Bool.and_eq_true.mp accepted
      constructor
      · exact ⟨subset x (by simp), fun hold => next_sound _ _ _ child hold pair.1⟩
      · exact ih (x::earlier) children (fun y hy => subset y (by simp [hy])) pair.2

/-- Fuel is a bound on certificate depth. Its exhaustion cannot discharge
a mathematical obligation. -/
def verify (lookup : RowDB) :
    Nat → List Nat → List Nat → Nat → Tree → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, 0, _ => true
  | _+1, _, _, _+1, .enough => false
  | _+1, u, held, n+1, .matching keys =>
    match visibleRows lookup u held keys with
    | none => false
    | some rows => decide (n+1 ≤ rows.length) && packed u rows
  | _+1, u, held, _+1, .completed key =>
    match visible lookup u held key with
    | some [] => true
    | _ => false
  | fuel+1, u, held, n+1, .branch key children =>
    match visible lookup u held key with
    | none => false
    | some row => checkChildren (verify lookup fuel) u n held row children

theorem verify_sound {missing : Nat → Bool} (lookup : RowDB)
    (required : ∀ key row, lookup key = some row → Needs missing row)
    (fuel : Nat) (u held : List Nat) (want : Nat) (proof : Tree)
    (locked : ∀ x ∈ held, missing x = false) (accepted : verify lookup fuel u held want proof = true) :
    want ≤ weight missing u := by
  induction fuel generalizing u held want proof with
  | zero => simp [verify] at accepted
  | succ fuel ih =>
    cases want with
    | zero => omega
    | succ n =>
      cases proof with
      | enough => simp [verify] at accepted
      | matching keys =>
        cases rowsEq : visibleRows lookup u held keys with
        | none => simp [verify, rowsEq] at accepted
        | some rows =>
          have h : n+1 ≤ rows.length ∧ packed u rows = true := by
            simpa [verify, rowsEq, Bool.and_eq_true] using accepted
          exact Nat.le_trans h.1 (packing_lower_bound rows u h.2
            (visibleRows_sound lookup required u held locked keys rows rowsEq))
      | completed key =>
        cases rowEq : visible lookup u held key with
        | none => simp [verify, rowEq] at accepted
        | some row =>
          cases row with
          | nil =>
            obtain ⟨x, hx, _⟩ := (visible_sound lookup required u held locked key [] rowEq).1
            simp at hx
          | cons x xs => simp [verify, rowEq] at accepted
      | branch key children =>
        cases rowEq : visible lookup u held key with
        | none => simp [verify, rowEq] at accepted
        | some row =>
          have active := visible_sound lookup required u held locked key row rowEq
          have checked : checkChildren (verify lookup fuel) u n held row children = true := by
            simpa [verify, rowEq] using accepted
          have allBranches := children_sound (verify lookup fuel) ih u n row held children active.2 checked
          obtain ⟨earlier, x, branch, heldEarlier, absent⟩ :=
            first_witness row held active.1 locked allBranches
          have lower := branch.2 heldEarlier
          have unit := cost_of_omission u x branch.1 absent
          omega

end OMA.Erdos142.Omission

#print axioms OMA.Erdos142.Omission.verify_sound

namespace OMA.Erdos142.Omission

/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose


def physicalSites (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: physicalSites (start+1) n

theorem physicalSites_inside (start n : Nat) {x : Nat} (hx : x ∈ physicalSites start n) :
    start ≤ x ∧ x < start+n := by
  induction n generalizing start with
  | zero => simp [physicalSites] at hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with first | later
    · omega
    · have h := ih (start+1) later
      omega

def available (fixedSites : List Nat) : List Nat :=
  (physicalSites 45 45).filter (allowed fixedSites)

def rightRow (fixedSites : List Nat) (key : Nat) : Option (List Nat) :=
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  if decide (a+3*d<90) && left.all fixedSites.contains then
    some (points.filter (fun x => decide (45≤x)))
  else none

theorem rightRow_required {s : Nat → Bool} (free : Free s 90)
    (fixedSites : List Nat) (prior : ∀ x ∈ fixedSites, s x = true)
    (key : Nat) (row : List Nat) (readBack : rightRow fixedSites key = some row) :
    Needs (fun j => !(s j)) row := by
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  change (if decide (a+3*d<90) && left.all fixedSites.contains then
    some (points.filter (fun x => decide (45≤x))) else none) = some row at readBack
  by_cases active : (decide (a+3*d<90) && left.all fixedSites.contains) = true
  · have eq : points.filter (fun x => decide (45≤x)) = row := by
      simpa [active] using readBack
    subst row
    obtain ⟨inside, allLeft⟩ := Bool.and_eq_true.mp active
    have need := physical_row free a d (by simp [d]) (of_decide_eq_true inside)
    apply project_required (original := points) need
    intro x hx excluded
    have small : x < 45 := by
      by_cases right : 45 ≤ x
      · exact False.elim (excluded (List.mem_filter.mpr ⟨hx, by simp [right]⟩))
      · omega
    have insideLeft : x ∈ left := List.mem_filter.mpr ⟨hx, by simp [small]⟩
    have fixedMember := List.contains_iff_mem.mp (List.all_eq_true.mp allLeft x insideLeft)
    simp [prior x fixedMember]
  · simp [active] at readBack

theorem complement_weight (s : Nat → Bool) (xs : List Nat) :
    weight s xs + weight (fun j => !(s j)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : s x <;> simp [weight, hx] <;> omega

theorem useful_filter (s accept : Nat → Bool) (xs : List Nat)
    (kept : ∀ x ∈ xs, s x = true → accept x = true) :
    weight s (xs.filter accept) = weight s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => kept y (by simp [hy]))
    cases ha : accept x with
    | true => simp [List.filter_cons, ha, weight, tail]
    | false =>
      have absent : s x = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        have yes := kept x (by simp) on
        rw [ha] at yes
        contradiction
      simp [List.filter_cons, ha, weight, absent, tail]

/-- The verifier at the root consumes actual left occupancy, actual forbidden
right sites and the desired numerical upper bound. Only the original physical
four-term-progression-free statement is assumed. -/
theorem certified_right {s : Nat → Bool} (free : Free s 90)
    (fixedSites : List Nat) (prior : ∀ x ∈ fixedSites, s x = true)
    (goal fuel : Nat) (certificate : Tree)
    (accepted : verify (rightRow fixedSites) fuel (available fixedSites) []
      ((available fixedSites).length-goal) certificate = true) :
    weight s (physicalSites 45 45) ≤ goal := by
  have right := verify_sound (missing := fun j => !(s j)) (rightRow fixedSites)
    (rightRow_required free fixedSites prior) fuel (available fixedSites) []
    ((available fixedSites).length-goal) certificate (by intro j hj; simp at hj) accepted
  have exactTotal := complement_weight s (available fixedSites)
  have kept : weight s (available fixedSites) = weight s (physicalSites 45 45) := by
    apply useful_filter
    intro j hj on
    have inside := physicalSites_inside 45 45 hj
    exact allowed_of_free free (by omega) on prior
  omega

end OMA.Erdos142.Omission

#print axioms OMA.Erdos142.Omission.rightRow_required
#print axioms OMA.Erdos142.Omission.certified_right

namespace OMA.Erdos142.Omission

def readAPs : Nat → Nat → List Nat × Nat
  | 0, data => ([],data)
  | n+1, data =>
    let tail := readAPs n (data/65536)
    ((data%65536)::tail.1, tail.2)

def parseMany (one : Nat → Option (Tree × Nat)) :
    Nat → Nat → Option (List Tree × Nat)
  | 0, data => some ([],data)
  | n+1, data =>
    match one data with
    | none => none
    | some (first, afterFirst) =>
      match parseMany one n afterFirst with
      | none => none
      | some (more, last) => some (first::more,last)

def decode : Nat → Nat → Option (Tree × Nat)
  | 0, _ => none
  | fuel+1, data =>
    let tag := data%256
    let tail := data/256
    if tag=0 then some (.enough,tail)
    else if tag≤45 then
      let (rows,left) := readAPs tag tail
      some (.matching rows,left)
    else if tag=128 then some (.completed (tail%65536),tail/65536)
    else if 129≤tag ∧ tag≤132 then
      match parseMany (decode fuel) (tag-128) (tail/65536) with
      | none => none
      | some (children,left) => some (.branch (tail%65536) children,left)
    else none

structure Entry where
  word : Nat
  depth : Nat
  encoded : Nat

def leftSites (w : Nat) : List Nat := (List.range 45).filter (fun j => w.testBit j)

def acceptedEntry (e : Entry) : Bool :=
  let fixedSites := leftSites e.word
  match decode e.depth e.encoded with
  | none => false
  | some (tree,left) =>
    decide (left=1) && verify (rightRow fixedSites) e.depth (available fixedSites) []
      ((available fixedSites).length-17) tree

def Statement (word : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → (∀ j ∈ leftSites word, s j = true) →
    weight s (physicalSites 45 45) ≤ 17

theorem entry_sound (e : Entry) (certified : acceptedEntry e = true) : Statement e.word := by
  intro s free held
  cases readBack : decode e.depth e.encoded with
  | none => simp [acceptedEntry,readBack] at certified
  | some witness =>
    obtain ⟨tree,left⟩ := witness
    have ok : left=1 ∧ verify (rightRow (leftSites e.word)) e.depth (available (leftSites e.word))
        [] ((available (leftSites e.word)).length-17) tree = true := by
      simpa [acceptedEntry,readBack,Bool.and_eq_true] using certified
    exact certified_right free (leftSites e.word) held 17 e.depth tree ok.2

/-- The executable lookup is separated from the already checked numerical witnesses. -/
structure Dictionary where
  has : Nat → Bool
  sound : ∀ w, has w = true → Statement w

def bucket (entries : List Entry) (certified : entries.all acceptedEntry = true) : Dictionary where
  has := fun w => entries.any (fun e => e.word == w)
  sound := by
    intro w ok
    obtain ⟨e, belongs, eq⟩ := List.any_eq_true.mp ok
    have same : e.word = w := beq_iff_eq.mp eq
    subst w
    exact entry_sound e (List.all_eq_true.mp certified e belongs)

def fork (pivot : Nat) (left right : Dictionary) : Dictionary where
  has := fun word => if word < pivot then left.has word else right.has word
  sound := by
    intro word good
    by_cases smaller : word < pivot
    · exact left.sound word (by simpa [smaller] using good)
    · exact right.sound word (by simpa [smaller] using good)

/-- A proof for a fixed left support applies to every larger support on the
same physical board. -/
def includesCore (larger smaller : Nat) : Bool :=
  (leftSites smaller).all (fun j => larger.testBit j)

theorem inherit_statement (small large : Nat)
    (contains : includesCore large small = true) (proved : Statement small) : Statement large := by
  intro s free held
  apply proved s free
  intro j hj
  have present := List.all_eq_true.mp contains j hj
  exact held j (List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1, present⟩)

structure ProvedWord where
  word : Nat
  bound : Statement word

def fromEntry (e : Entry) (ok : acceptedEntry e = true) : ProvedWord :=
  ⟨e.word, entry_sound e ok⟩

structure WordMember where
  word : Nat
  parent : ProvedWord

def certifiedMember (m : WordMember) : Bool := includesCore m.word m.parent.word

def inheritedBucket (members : List WordMember) (ok : members.all certifiedMember = true) : Dictionary where
  has := fun w => members.any (fun m => m.word == w)
  sound := by
    intro w recognized
    obtain ⟨m, found, eq⟩ := List.any_eq_true.mp recognized
    have same : m.word = w := beq_iff_eq.mp eq
    subst w
    exact inherit_statement m.parent.word m.word (List.all_eq_true.mp ok m found) m.parent.bound


/-- Canonical Huffman books use consecutive code words at each depth. -/
structure PackedBook where
  counts : List Nat
  symbols : Array Nat

def readSymbol (symbols : Array Nat) : List Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | [], _, _, _ => none
  | count :: more, prefix, offset, data =>
    if data ≤ 1 then none else
    let code := 2 * prefix + data % 2
    if code < count then
      (symbols[offset + code]?).map (fun value => (value, data / 2))
    else
      readSymbol symbols more (code - count) (offset + count) (data / 2)

def PackedBook.read (b : PackedBook) (data : Nat) : Option (Nat × Nat) :=
  readSymbol b.symbols b.counts 0 0 data

structure TreeAlphabet where
  progressions : Array Nat
  tags : PackedBook
  first : PackedBook
  gaps : PackedBook
  pivot : PackedBook

def remainingRows (b : TreeAlphabet) :
    Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, data => some ([], data)
  | n + 1, previous, data => do
    let (gap, tail) ← b.gaps.read data
    let index := previous + gap + 1
    let point ← b.progressions[index]?
    let (others, rest) ← remainingRows b n index tail
    return (point :: others, rest)

def unpackTree (b : TreeAlphabet) : Nat → Nat → Option (Tree × Nat)
  | 0, _ => none
  | fuel + 1, data => do
    let (tag, tail) ← b.tags.read data
    if tag = 0 then return (.enough, tail)
    else if tag ≤ 45 then
      let (first, rest) ← b.first.read tail
      let item ← b.progressions[first]?
      let (others, ending) ← remainingRows b (tag - 1) first rest
      return (.matching (item :: others), ending)
    else if tag = 128 then
      let (pivot, rest) ← b.pivot.read tail
      let item ← b.progressions[pivot]?
      return (.completed item, rest)
    else if 129 ≤ tag ∧ tag ≤ 132 then
      let (pivot, rest) ← b.pivot.read tail
      let item ← b.progressions[pivot]?
      let (children, ending) ← parseMany (unpackTree b fuel) (tag - 128) rest
      return (.branch item children, ending)
    else none

def compactAccepted (book : TreeAlphabet) (e : Entry) : Bool :=
  let fixedSites := leftSites e.word
  match unpackTree book e.depth e.encoded with
  | none => false
  | some (tree, residual) =>
    decide (residual = 1) && verify (rightRow fixedSites) e.depth (available fixedSites) []
      ((available fixedSites).length - 17) tree

theorem compactSound (book : TreeAlphabet) (e : Entry)
    (certified : compactAccepted book e = true) : Statement e.word := by
  intro s free held
  cases readBack : unpackTree book e.depth e.encoded with
  | none => simp [compactAccepted, readBack] at certified
  | some witness =>
    obtain ⟨tree, residual⟩ := witness
    have checked : residual = 1 ∧ verify (rightRow (leftSites e.word)) e.depth
        (available (leftSites e.word)) [] ((available (leftSites e.word)).length - 17) tree = true := by
      simpa [compactAccepted, readBack, Bool.and_eq_true] using certified
    exact certified_right free (leftSites e.word) held 17 e.depth tree checked.2

def compactCore (book : TreeAlphabet) (e : Entry)
    (certified : compactAccepted book e = true) : ProvedWord := ⟨e.word, compactSound book e certified⟩

def sharedBounds (cores : List ProvedWord) : Dictionary where
  has := fun w => cores.any (fun p => includesCore w p.word)
  sound := by
    intro w yes
    obtain ⟨p, _, matched⟩ := List.any_eq_true.mp yes
    exact inherit_statement p.word w matched p.bound


set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def physicalAlphabet : TreeAlphabet :=
  ⟨#[608,607,337,430,86,519,606,605,82,345,74,75,161,67,2000,165,76,425,1911,155,163,336,72,246,66,71,245,244,695,429,77,173,604,259,424,694,334,347,335,603,426,1999,260,338,156,520,2087,172,255,346,422,518,1910,423,2086,333,339,516,427,247,517,515,248,434,73,160,521,65,83,164,428,162,157,70,158,258,693,602,514,513,344,68,154,249,251,692,433,159,432,782,169,431,170,81,79,1998,254,253,340,78,332,256,1909,69,2435,167,243,80,1823,84,168,691,512,85,2172,601,343,166,1734,171,153,2085,342,1996,421,64,1997,257,781,252,242,2434,1733,250,1820,1214,511,341,778,690,2261,1123,1213,600,1124,1908,1212,2260,1304,780,2347,868,689,2169,152,1912,1818,779,331,1209,956,869,1034,1727,2174,1288,2345,1303,420,1282,1822,2084,1729,2250,1391,2070,2258,2168,1907,1297,1895,2348,1817,1302,2167,1632,2170,1634,1728,2259,1547,2430,1980,599,1378,1554,2173,1033,509,1022,1726,2079,1563,1816,2080,1990,1287,1546,2257,1456,2340,2433,241,1301,1722,1556,2161,63,1283,2522,1906,510,1819,688,1551,777,2431,1387,867,1474,2171,1732,1718,330,1299,1106,1894,1635,1638,1991,1475,2083,2160,1377,1390,1721,2520,1385,1896,1892,1194,1717,2081,1564,2432,1122,1645,1821,2166,1286,1810,2344,2074,1811,1992,1565,2255,1210,1198,1552,1463,1985,1462,2078,2251,1631,2162,2521,1111,1300,2342,419,1386,2072,508,1633,1643,1199,1376,1473,933,842,1121,1455,1994,1375,1987,2256,1720,2341,329,1652,1902,1289,1995,1476,1891,1982,2073,844,1630,2346,2252,1642,2082,151,1298,1110,1200,1374,1644,1032,598,1109,1981,776,1904,1108,1208,1465,1636,507,1372,62,866,1370,1988,2163,1389,1545,1373,1211,1296,1986,1461,1905,1371,1805,2071,1207,1731,1993,1369,1104,1719,597,1899,1477,1031,755,1460,1983,1724,1989,1295,687,1815,1119,1206,310,1738,1205,240,328,1901,853,1807,1809,1725,1454,1464,1107,1640,1903,2254,2076,1120,1812,417,1281,1641,2165,2343,1018,1898,1562,1806,1021,1651,418,1388,843,1103,1284,1466,1196,1555,1365,1893,239,1715,1808,754,1105,1984,1637,2075,686,1368,1467,1814,1042,1736,1897,1285,1553,763,940,854,943,1384,1544,666,1195,1550,1716,1825,1020,1192,576,1383,1723,506,865,1804,932,1278,1543,2253,1813,596,1029,1542,942,1457,150,852,1041,1627,1649,840,2077,760,1030,1118,577,1478,1900,665,944,2164,1130,1561,761,674,764,1043,1197,1472,1458,575,1382,309,416,1040,61,941,1548,762,1099,1129,1629,1737,664,1019,1453,775,951,1293,841,1117,1549,1647,673,848,954,1128,1628,931,1102,1277,1279,1366,1803,238,595,752,926,1217,592,925,1017,1824,955,1039,1913,132,396,1541,1639,1559,774,939,924,937,1028,1216,1451,1739,327,684,864,952,1280,593,685,308,851,1470,1730,836,1459,928,1190,1363,663,863,1204,220,1735,594,927,1650,672,838,1116,1193,1364,770,149,221,483,488,494,773,930,1015,1215,1292,1469,1560,1648,237,502,753,835,1471,413,486,772,950,1027,236,683,759,1016,1294,1380,487,505,750,858,1367,574,771,861,1127,1826,591,850,326,395,399,573,583,849,862,929,485,572,837,860,1012,1025,1191,60,219,661,839,935,1026,1114,1540,1557,503,847,1035,1113,1115,43,307,415,670,751,953,1013,1014,1038,1188,1290,1452,57,314,504,580,671,748,758,769,936,1126,1187,1558,56,414,579,747,846,857,938,1100,493,501,584,749,1112,146,147,148,234,484,678,682,859,923,949,1125,1291,1379,1381,235,325,397,398,492,856,1011,1101,59,142,143,323,403,411,412,660,681,767,768,1036,1037,1189,1276,1539,1646,58,131,144,145,223,233,668,679,845,1201,1203,1468,47,48,52,55,140,230,232,324,402,491,500,589,590,662,667,680,757,765,766,934,945,1023],
  ⟨[0,2,2,2,3,1,1,1,1,1,1,1,2], #[5,130,6,129,4,131,7,8,132,9,10,11,12,3,13,14,15,16]⟩,
  ⟨[0,0,1,5,4,12,17,17,7,18,21,17,27,17,15,22], #[0,1,2,4,6,7,3,5,14,17,9,10,11,12,13,15,16,18,19,22,27,31,8,20,21,23,24,25,26,28,29,32,33,34,39,41,42,46,50,30,35,36,37,38,40,43,44,45,47,48,49,52,53,54,56,63,51,57,58,59,60,62,66,55,61,64,65,69,70,71,72,73,74,75,76,77,95,102,104,108,111,67,68,79,80,81,83,84,85,86,87,88,89,91,92,96,103,114,121,131,140,148,78,93,98,99,100,110,113,115,116,118,126,127,135,141,142,155,159,90,94,97,101,105,106,107,109,112,119,123,129,132,137,138,139,143,144,147,150,157,160,161,163,169,178,183,82,117,122,124,128,133,134,146,151,152,164,165,167,179,180,185,234,130,145,149,153,156,170,171,173,186,191,206,209,227,242,327,136,175,177,181,182,189,196,197,200,207,210,211,214,216,218,219,225,240,246,248,255,267]⟩,
  ⟨[0,0,0,3,8,14,23,14,20,25,36,49,70,78,62,45,38,48], #[0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,48,49,54,44,46,47,50,51,52,53,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,81,83,84,79,80,82,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,104,106,107,110,103,105,108,109,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,132,133,136,137,138,139,142,143,145,147,151,154,156,130,131,134,135,140,141,144,146,148,149,150,152,153,155,157,158,159,160,161,162,163,164,165,167,170,171,172,173,174,176,177,178,179,180,181,182,183,186,187,188,190,198,203,210,213,215,221,226,228,166,168,169,175,184,185,189,191,192,193,194,195,196,197,199,200,201,202,204,205,206,207,208,209,211,212,214,217,219,220,222,223,224,225,227,229,230,232,233,234,235,236,237,238,239,241,242,245,246,247,248,250,251,252,253,255,256,257,260,261,264,265,266,268,270,273,278,290,305,310,216,218,231,240,243,244,249,254,258,259,262,263,267,269,271,272,274,275,276,277,279,280,281,282,283,285,287,289,291,293,295,296,298,299,300,301,302,303,306,307,308,309,311,313,314,316,317,318,321,322,323,324,325,326,327,328,329,331,332,335,336,340,343,344,349,353,354,359,362,364,365,369,372,377,381,385,389,394,284,286,288,292,294,297,304,312,315,319,320,330,333,334,338,339,341,342,345,346,347,348,350,355,356,357,358,360,361,363,366,367,368,373,374,375,376,379,380,382,386,390,393,395,397,398,401,405,406,407,409,410,415,416,419,421,436,443,461,462,465,499,337,351,370,371,383,384,388,391,399,400,402,403,404,412,413,417,420,424,426,427,428,430,431,432,437,446,448,451,456,458,459,460,466,469,472,474,478,480,481,482,483,488,492,497,530,378,387,392,396,408,411,414,418,423,425,433,435,438,439,441,442,444,445,447,450,452,453,455,475,477,484,485,489,493,498,513,514,516,538,545,550,557,605,352,429,434,440,449,464,467,468,473,476,491,495,496,502,503,505,506,508,510,511,512,515,517,519,520,525,528,532,534,536,541,546,547,549,563,564,566,570,571,575,576,579,588,589,593,606,616,635]⟩,
  ⟨[0,0,0,0,3,5,26,54,113,129,81,76,44,39,36,27,2], #[14,15,18,10,41,52,61,78,17,20,21,34,38,40,46,54,79,94,95,102,104,105,107,108,112,114,118,123,126,132,134,156,163,172,50,53,69,82,96,120,121,135,136,140,142,144,145,147,148,153,155,164,165,166,170,171,173,175,177,178,180,182,184,187,188,192,194,195,200,203,205,214,215,216,220,222,224,231,236,238,239,242,243,256,271,286,313,320,2,19,36,43,44,55,56,64,65,97,100,106,115,117,122,124,125,130,131,141,143,146,150,154,158,159,162,167,174,176,179,181,183,185,186,189,190,196,199,201,202,204,206,207,208,209,210,211,213,219,221,229,230,235,237,240,241,245,247,248,249,251,252,257,258,259,260,262,263,264,269,270,272,273,274,276,280,283,285,288,289,293,294,295,296,298,299,302,303,306,307,308,312,324,326,329,336,342,343,345,348,350,356,364,374,378,380,382,383,404,406,419,420,7,12,23,26,32,39,57,58,59,62,67,70,71,73,77,85,87,98,99,111,116,133,139,152,168,169,191,193,197,198,212,217,218,223,226,232,233,234,246,253,254,255,261,265,266,267,268,275,277,278,281,282,287,291,297,301,304,310,311,314,315,316,317,318,319,321,327,328,330,333,335,337,338,339,340,344,346,347,349,351,352,353,354,358,359,360,361,362,363,366,367,368,370,371,375,376,377,381,384,385,387,389,390,391,392,393,394,396,400,408,410,411,414,415,416,422,423,424,425,430,434,435,440,441,449,451,461,467,470,24,25,27,29,72,74,76,83,89,101,103,110,137,138,227,244,250,279,284,290,292,305,309,322,323,331,332,341,355,357,369,372,379,386,395,397,398,399,401,402,403,407,412,413,418,427,428,429,431,432,436,437,439,444,445,446,447,448,452,453,455,458,459,460,463,464,465,468,478,481,482,492,498,499,502,516,525,529,530,537,549,6,13,16,22,28,35,51,60,84,90,151,157,225,300,365,373,405,409,426,433,438,450,454,457,472,475,479,480,485,487,488,489,491,494,495,500,501,507,508,509,510,511,512,513,517,518,521,522,524,527,528,533,535,543,546,548,553,555,557,561,562,564,565,567,570,576,580,581,582,584,586,591,597,607,628,631,48,92,128,149,421,456,462,469,471,473,486,493,514,520,526,536,550,551,552,554,558,566,568,569,571,575,578,579,585,595,596,600,602,609,611,618,620,622,624,632,633,638,643,650,3,11,30,81,93,388,442,474,477,490,515,532,534,538,540,547,559,572,603,613,615,617,623,625,627,630,637,639,640,645,646,648,649,656,662,670,688,692,697,5,129,161,228,417,466,483,484,497,506,539,545,560,574,588,598,606,608,612,614,621,626,647,659,661,674,675,678,680,682,689,696,713,714,725,726,80,91,119,127,325,504,505,541,577,587,592,593,601,605,619,629,641,658,660,664,669,683,687,693,710,716,724,0,1]⟩⟩

def exampleCore1915 : ProvedWord := compactCore physicalAlphabet ⟨32676235709899, 3, 0x1bb51a0626304b00143010c04034ce21107a2⟩ (by decide +kernel)
#print axioms OMA.Erdos142.Omission.exampleCore1915
def exampleCore929 : ProvedWord := compactCore physicalAlphabet ⟨29262096894427, 4, 0x307ee6636a37a9c1f3401126304b00143010c04034ce21107d293a⟩ (by decide +kernel)
#print axioms OMA.Erdos142.Omission.exampleCore929
def exampleCore1524 : ProvedWord := compactCore physicalAlphabet ⟨31778487010231, 7, 0x24881b829abc89f57e71579e924b77d5f443ea81cefe75e9eacc5f6441eed4681898c12c0050c0430100d3388441e887ab54f5ea⟩ (by decide +kernel)
#print axioms OMA.Erdos142.Omission.exampleCore1524
end OMA.Erdos142.Omission
