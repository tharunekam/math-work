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

/-- A direct physical AP-omission certificate for this exact known left pattern. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem bound_23_31774417094503 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([0, 1, 2, 5, 6, 8, 9, 10, 19, 20, 22, 23, 25, 26, 27, 33, 34, 37, 38, 39, 42, 43, 44] : List Nat), s i = true) :
    weight s (physicalSites 45 45) ≤ 17 := by
  exact certified_right free [0, 1, 2, 5, 6, 8, 9, 10, 19, 20, 22, 23, 25, 26, 27, 33, 34, 37, 38, 39, 42, 43, 44] held 17 2
    (.branch 165 [.matching [67, 86, 71, 76, 82], .matching [608, 337, 519, 430, 72], .matching [161, 75, 608, 519, 430], .matching [163, 345, 337, 77, 74]]) (by decide +kernel)

/-- A direct physical AP-omission certificate for this exact known left pattern. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem bound_21_31782819950136 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([3, 4, 5, 9, 10, 11, 13, 14, 16, 20, 21, 23, 24, 25, 35, 37, 38, 39, 42, 43, 44] : List Nat), s i = true) :
    weight s (physicalSites 45 45) ≤ 19 := by
  exact certified_right free [3, 4, 5, 9, 10, 11, 13, 14, 16, 20, 21, 23, 24, 25, 35, 37, 38, 39, 42, 43, 44] held 19 5
    (.branch 1640 [.branch 1814 [.branch 1465 [.branch 1554 [.matching [2000, 1911, 67, 172, 169, 71, 75], .matching [2170, 1906, 1994, 2000, 1911, 1038, 600]], .matching [2081, 937, 2170, 2000, 1911, 779, 607, 168]], .matching [1550, 1911, 2170, 2081, 2000, 1123, 1034, 1212, 337]], .matching [1816, 1911, 848, 2081, 2170, 2000, 1550, 1303, 1214, 255]]) (by decide +kernel)

/-- A direct physical AP-omission certificate for this exact known left pattern. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem bound_22_25467307297479 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([0, 1, 2, 6, 7, 9, 11, 17, 18, 19, 22, 23, 24, 28, 31, 32, 35, 37, 40, 41, 42, 44] : List Nat), s i = true) :
    weight s (physicalSites 45 45) ≤ 18 := by
  exact certified_right free [0, 1, 2, 6, 7, 9, 11, 17, 18, 19, 22, 23, 24, 28, 31, 32, 35, 37, 40, 41, 42, 44] held 18 6
    (.branch 1638 [.branch 1811 [.branch 2252 [.branch 1553 [.branch 1819 [.matching [2261, 1998, 67, 172, 71, 169, 75], .matching [2259, 1643, 2261, 1734, 781, 691, 428]], .matching [2081, 2261, 2259, 1734, 67, 431, 72, 259]], .matching [1108, 1997, 2259, 2081, 1734, 1210, 1477, 162, 347]], .matching [931, 1547, 1899, 2261, 1108, 2259, 2081, 1387, 338, 172]], .matching [1022, 1374, 2430, 2166, 1198, 2259, 2261, 1108, 931, 2081, 1301]]) (by decide +kernel)

end OMA.Erdos142.Omission

#print axioms OMA.Erdos142.Omission.bound_23_31774417094503
#print axioms OMA.Erdos142.Omission.bound_21_31782819950136
#print axioms OMA.Erdos142.Omission.bound_22_25467307297479
