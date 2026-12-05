import Init

namespace W40MaskSolver

def flip (i : Nat) := if i%2=0 then i+1 else i-1
def truth (v : Nat → Bool) (i : Nat) := v (i/2) = decide (i%2=1)
def Good (v : Nat → Bool) (s : Nat) := ∀ i, s.testBit i = true → ¬ truth v i
def Models (v : Nat → Bool) (row : Nat) := ∃ i, row.testBit i = true ∧ truth v i

theorem opposite (v : Nat → Bool) (i : Nat) : truth v (flip i) ↔ ¬ truth v i := by
  have a : flip i / 2 = i/2 := by unfold flip; split <;> omega
  have b : flip i % 2 = 1 ↔ ¬ i%2=1 := by unfold flip; split <;> omega
  unfold truth
  rw [a]
  by_cases hi : i%2=1
  · have hn : ¬ flip i%2=1 := fun hf => b.mp hf hi
    simp [hi,hn]
  · simp [hi,b.mpr hi]

theorem insert {v : Nat → Bool} {s i : Nat} (hg : Good v s) (h : ¬ truth v i) :
    Good v (s ||| 2^i) := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with held | rfl
  · exact hg j held
  · exact h

def free (row s : Nat) := row ^^^ (row &&& s)

theorem free_model {v : Nat → Bool} {s r : Nat} (hg : Good v s) (hr : Models v r) :
    Models v (free r s) := by
  obtain ⟨i,hi,ht⟩ := hr
  have hs : s.testBit i = false := by
    cases he : s.testBit i
    · rfl
    · exact False.elim (hg i he ht)
  exact ⟨i,by simp [free,hi,hs],ht⟩

def step (s row : Nat) : Option Nat :=
  let f := free row s
  if f = 0 then none
  else if f = 2^f.log2 then some (s ||| 2^(flip f.log2))
  else some s

def Invariant (v : Nat → Bool) : Option Nat → Prop
  | none => False
  | some s => Good v s

theorem step_valid {v : Nat → Bool} {s row : Nat} (hg : Good v s) (hr : Models v row) :
    Invariant v (step s row) := by
  obtain ⟨i,hi,ht⟩ := free_model hg hr
  unfold step
  dsimp only
  split
  next hz => rw [hz,Nat.zero_testBit] at hi; contradiction
  next =>
    split
    next he =>
      have bit := hi
      rw [he,Nat.testBit_two_pow] at bit
      have eq := of_decide_eq_true bit
      apply insert hg
      exact fun opp => (opposite v _).mp opp (by simpa only [eq] using ht)
    next => exact hg

def sweep (rows : List Nat) (s : Nat) : Option Nat :=
  match rows with
  | [] => some s
  | r::rs => do sweep rs (← step s r)

theorem sweep_valid {v : Nat → Bool} (rows : List Nat) (hm : ∀ r ∈ rows, Models v r)
    {s : Nat} (hg : Good v s) : Invariant v (sweep rows s) := by
  induction rows generalizing s with
  | nil => exact hg
  | cons r rs ih =>
    have hs := step_valid hg (hm r (List.mem_cons_self ..))
    cases he : step s r with
    | none => simpa [sweep,he] using (show False from by simp only [he,Invariant] at hs)
    | some t =>
      have gt : Good v t := by simpa only [he,Invariant] using hs
      simpa [sweep,he] using ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) gt

def rounds (rows : List Nat) : Nat → Nat → Option Nat
  | 0,s => some s
  | n+1,s => do
    let t ← sweep rows s
    if t = s then some s else rounds rows n t

theorem rounds_valid {v : Nat → Bool} (rows : List Nat) (hm : ∀ r ∈ rows, Models v r)
    (n s : Nat) (hg : Good v s) : Invariant v (rounds rows n s) := by
  induction n generalizing s with
  | zero => exact hg
  | succ n ih =>
    have hs := sweep_valid rows hm hg
    cases he : sweep rows s with
    | none => simpa [rounds,he] using (show False from by simp only [he,Invariant] at hs)
    | some t =>
      have gt : Good v t := by simpa only [he,Invariant] using hs
      by_cases eq : t=s
      · simpa [rounds,he,eq,Invariant] using hg
      · simpa [rounds,he,eq] using ih t gt

inductive Plan where
  | leaf
  | node (i : Nat) (yes no : Plan)

def solve (rows : List Nat) (s : Nat) : Plan → Bool
  | .leaf => (rounds rows 24 s).isNone
  | .node i a b =>
    match sweep rows s with
    | none => true
    | some t => solve rows (t ||| 2^(flip i)) a && solve rows (t ||| 2^i) b

theorem impossible {v : Nat → Bool} (rows : List Nat) (hm : ∀ r ∈ rows, Models v r)
    (s : Nat) (hg : Good v s) (t : Plan) (ok : solve rows s t = true) : False := by
  induction t generalizing s with
  | leaf =>
    have h := rounds_valid rows hm 24 s hg
    cases he : rounds rows 24 s with
    | none => simp only [he,Invariant] at h
    | some x => simp [solve,he] at ok
  | node i a b ia ib =>
    have h := sweep_valid rows hm hg
    cases he : sweep rows s with
    | none => simp only [he,Invariant] at h
    | some t =>
      have gt : Good v t := by simpa only [he,Invariant] using h
      simp only [solve,he,Bool.and_eq_true] at ok
      by_cases p : truth v i
      · exact ia _ (insert gt (fun hx => (opposite v i).mp hx p)) ok.1
      · exact ib _ (insert gt p) ok.2

end W40MaskSolver
#print axioms W40MaskSolver.impossible
