import ParallelPropagation

/-!
Soundness of a unit-propagation certificate with explicit masks at every node.
Each input of a node references an earlier literal. A node may also keep deductions
previously obtained for its output literal.
-/
namespace E107.ParallelCertificate
open ParallelPropagation

structure Fact where
  lit : Nat
  mask : Nat

structure Reason where
  row : Nat
  previous : Nat
  dependencies : List Nat

def readEarlier (table : Nat → Fact) (k lit idx : Nat) : Nat :=
  if idx < k && (table idx).lit == lit then (table idx).mask else 0

def premises (table : Nat → Fact) (k pivot window : Nat) :
    List Nat → List Nat → Nat
  | [], _ => window
  | l :: ls, j :: js =>
    if l = pivot then premises table k pivot window ls js else
      readEarlier table k (l ^^^ 1) j &&& premises table k pivot window ls js
  | _ :: _, [] => 0

def allowed (db : Nat → Option (List Nat)) (seed : Nat → Nat)
    (table : Nat → Fact) (reasons : Nat → Reason) (window k : Nat) : Nat :=
  let f := table k
  let r := reasons k
  let viaRow := match db r.row with
    | none => 0
    | some ls => premises table k f.lit window ls r.dependencies
  seed f.lit ||| readEarlier table k f.lit r.previous ||| viaRow

def validNode (db : Nat → Option (List Nat)) (seed : Nat → Nat)
    (table : Nat → Fact) (reasons : Nat → Reason) (window k : Nat) : Bool :=
  let mask := (table k).mask
  mask &&& allowed db seed table reasons window k == mask

private theorem read_sound {P : Nat → Prop} {table : Nat → Fact} {k i : Nat}
    (earlier : ∀ j < k, (table j).mask.testBit i = true → P (table j).lit)
    (lit j : Nat) (hb : (readEarlier table k lit j).testBit i = true) : P lit := by
  unfold readEarlier at hb
  split at hb
  next h =>
    obtain ⟨lt, eq⟩ : j < k ∧ (table j).lit = lit := by simpa using h
    exact eq ▸ earlier j lt hb
  next => simp at hb

private theorem premise_sound {P : Nat → Prop} {table : Nat → Fact} {k i pivot window : Nat}
    (earlier : ∀ j < k, (table j).mask.testBit i = true → P (table j).lit)
    (ls js : List Nat) {l : Nat} (mem : l ∈ ls) (ne : l ≠ pivot)
    (hb : (premises table k pivot window ls js).testBit i = true) : P (l ^^^ 1) := by
  induction ls generalizing js with
  | nil => simp at mem
  | cons a ls ih =>
    cases js with
    | nil => simp [premises] at hb
    | cons j js =>
      by_cases eq : a = pivot
      · subst a
        exact ih js ((List.mem_cons.mp mem).resolve_left ne) (by simpa [premises] using hb)
      · simp only [premises, if_neg eq, Nat.testBit_and, Bool.and_eq_true] at hb
        rcases List.mem_cons.mp mem with rfl | ht
        · exact read_sound earlier _ _ hb.1
        · exact ih js ht hb.2

theorem sound {P : Nat → Prop} (opposite : ∀ l, P l → P (l ^^^ 1) → False)
    {db : Nat → Option (List Nat)} (satisfied : ∀ r ls, db r = some ls → ∃ l ∈ ls, P l)
    {seed : Nat → Nat} {i : Nat} (initial : ∀ l, (seed l).testBit i = true → P l)
    {table : Nat → Fact} {reasons : Nat → Reason} {window n : Nat}
    (valid : ∀ k < n, validNode db seed table reasons window k = true)
    (k : Nat) (hk : k < n) (bit : (table k).mask.testBit i = true) : P (table k).lit := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have prev : ∀ j < k, (table j).mask.testBit i = true → P (table j).lit :=
      fun j hj => ih j hj (Nat.lt_trans hj hk)
    have eq : (table k).mask &&& allowed db seed table reasons window k = (table k).mask :=
      beq_iff_eq.mp (valid k hk)
    have both := congrArg (fun a : Nat => a.testBit i) eq
    simp only [Nat.testBit_and, bit, Bool.true_and] at both
    simp only [allowed, Nat.testBit_or, Bool.or_eq_true] at both
    rcases both with (base | old) | viaRow
    · exact initial _ base
    · exact read_sound prev _ _ old
    · split at viaRow
      next => simp at viaRow
      next ls hls =>
        obtain ⟨l, mem, yes⟩ := satisfied _ ls hls
        by_cases e : l = (table k).lit
        · exact e ▸ yes
        · exact (opposite l yes (premise_sound prev _ _ mem e viaRow)).elim

end E107.ParallelCertificate
