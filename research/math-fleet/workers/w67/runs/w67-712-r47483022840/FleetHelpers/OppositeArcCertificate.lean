import Std

namespace FleetHelpers.OppositeArcCertificate

abbrev Rows := Nat → Nat → Bool
abbrev Conflicts := Nat → Nat → Nat → Bool

def countRow (choose : Nat → Bool) : List Nat → Nat
  | [] => 0
  | v :: vs => (if choose v then 1 else 0) + countRow choose vs

def rowSum (value : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => value i + rowSum value is

def arcCount (n : Nat) (choose : Rows) : Nat :=
  rowSum (fun i => countRow (choose i) (List.range n)) (List.range n)

/-- The maximum independent-set recurrence restricted to the available vertices. -/
def independentBound (conflict : Nat → Nat → Bool) :
    List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | v :: vs, available =>
    if available v then
      max (independentBound conflict vs available)
        (1 + independentBound conflict vs (fun w => available w && !(conflict v w)))
    else independentBound conflict vs available

theorem countRow_le_independentBound (conflict : Nat → Nat → Bool) (choose : Nat → Bool)
    (independent : ∀ v w, choose v = true → choose w = true → conflict v w = false)
    (vs : List Nat) (available : Nat → Bool)
    (permitted : ∀ w ∈ vs, choose w = true → available w = true) :
    countRow choose vs ≤ independentBound conflict vs available := by
  induction vs generalizing available with
  | nil => simp [countRow, independentBound]
  | cons v vs ih =>
    have tailPermitted : ∀ w ∈ vs, choose w = true → available w = true := by
      intro w hw hc
      exact permitted w (List.mem_cons_of_mem _ hw) hc
    by_cases hv : choose v = true
    · have ha := permitted v (by simp) hv
      have sub := ih (fun w => available w && !(conflict v w)) (by
        intro w hw hc
        simp [tailPermitted w hw hc, independent v w hv hc])
      have le := Nat.le_trans (Nat.add_le_add_left sub 1)
        (Nat.le_max_right (independentBound conflict vs available) _)
      simpa [countRow, hv, independentBound, ha] using le
    · have sub := ih available tailPermitted
      by_cases ha : available v = true
      · simpa [countRow, independentBound, hv, ha] using
          (Nat.le_trans sub (Nat.le_max_left (independentBound conflict vs available)
            (1 + independentBound conflict vs (fun w => available w && !(conflict v w)))))
      · simpa [countRow, independentBound, hv, ha] using sub

theorem rowSum_mono (a b : Nat → Nat) (rows : List Nat) (h : ∀ i, a i ≤ b i) :
    rowSum a rows ≤ rowSum b rows := by
  induction rows with
  | nil => simp [rowSum]
  | cons i is ih => exact Nat.add_le_add (h i) ih

def relaxation (n : Nat) (conflict : Conflicts) (allowed : Rows) : Nat :=
  rowSum (fun i => independentBound (conflict i) (List.range n) (allowed i)) (List.range n)

def LocallyIndependent (conflict : Conflicts) (choose : Rows) : Prop :=
  ∀ i j k, choose i j = true → choose i k = true → conflict i j k = false

def Permitted (allowed choose : Rows) : Prop :=
  ∀ i j, choose i j = true → allowed i j = true

def OppositeFree (choose : Rows) : Prop :=
  ∀ i j, choose i j = true → choose j i = false

theorem arcCount_le_relaxation (n : Nat) (conflict : Conflicts) (allowed choose : Rows)
    (hi : LocallyIndependent conflict choose) (hp : Permitted allowed choose) :
    arcCount n choose ≤ relaxation n conflict allowed := by
  apply rowSum_mono
  intro i
  exact countRow_le_independentBound (conflict i) (choose i) (hi i)
    (List.range n) (allowed i) (fun w _ hc => hp i w hc)

def without (allowed : Rows) (i j : Nat) : Rows :=
  fun a b => if a = i ∧ b = j then false else allowed a b

theorem permitted_without (allowed choose : Rows) (i j : Nat) (h : choose i j = false)
    (hp : Permitted allowed choose) : Permitted (without allowed i j) choose := by
  intro a b hab
  by_cases p : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := p
    simp [h] at hab
  · simpa [without, p] using hp a b hab

/-- A zero token closes a row-sum leaf. The positive token 1+i*n+j branches first
on removing i→j and then on removing j→i. Return the unconsumed suffix. -/
def run (n target : Nat) (conflict : Conflicts) :
    Nat → Rows → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, allowed, 0 :: tail =>
    if relaxation n conflict allowed < target then some tail else none
  | fuel + 1, allowed, (code + 1) :: tail =>
    let i := code / n
    let j := code % n
    if i < j ∧ j < n then
      match run n target conflict fuel (without allowed i j) tail with
      | none => none
      | some rest => run n target conflict fuel (without allowed j i) rest
    else none

theorem run_sound (n target : Nat) (conflict : Conflicts) (choose : Rows)
    (hi : LocallyIndependent conflict choose) (ho : OppositeFree choose)
    (fuel : Nat) (allowed : Rows) (input rest : List Nat)
    (hp : Permitted allowed choose) (accepted : run n target conflict fuel allowed input = some rest) :
    arcCount n choose < target := by
  induction fuel generalizing allowed input rest with
  | zero => simp [run] at accepted
  | succ fuel ih =>
    cases input with
    | nil => simp [run] at accepted
    | cons token tail =>
      cases token with
      | zero =>
        by_cases h : relaxation n conflict allowed < target
        · exact Nat.lt_of_le_of_lt (arcCount_le_relaxation n conflict allowed choose hi hp) h
        · simp [run, h] at accepted
      | succ code =>
        let i := code / n
        let j := code % n
        change (if i < j ∧ j < n then
              match run n target conflict fuel (without allowed i j) tail with
              | none => none
              | some suf => run n target conflict fuel (without allowed j i) suf
            else none) = some rest at accepted
        by_cases valid : i < j ∧ j < n
        · rw [if_pos valid] at accepted
          cases left : run n target conflict fuel (without allowed i j) tail with
          | none => simp [left] at accepted
          | some suf =>
            rw [left] at accepted
            cases edge : choose i j with
            | false => exact ih _ _ _ (permitted_without allowed choose i j edge hp) left
            | true => exact ih _ _ _ (permitted_without allowed choose j i (ho i j edge) hp) accepted
        · simp [valid] at accepted

def initiallyAllowed : Rows := fun i j => decide (i ≠ j)

def verify (n target : Nat) (conflict : Conflicts) (tape : List Nat) : Bool :=
  match run n target conflict tape.length initiallyAllowed tape with
  | some [] => true
  | _ => false

theorem verify_sound (n target : Nat) (conflict : Conflicts) (tape : List Nat)
    (checked : verify n target conflict tape = true) (choose : Rows)
    (loopFree : ∀ i, choose i i = false) (hi : LocallyIndependent conflict choose)
    (ho : OppositeFree choose) : arcCount n choose < target := by
  have hp : Permitted initiallyAllowed choose := by
    intro i j hij
    have h : i ≠ j := by
      intro he
      subst j
      simp [loopFree] at hij
    simp [initiallyAllowed, h]
  cases status : run n target conflict tape.length initiallyAllowed tape with
  | none => simp [verify, status] at checked
  | some rest => exact run_sound n target conflict choose hi ho _ _ _ _ hp status

end FleetHelpers.OppositeArcCertificate
