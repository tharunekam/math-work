module
public import StarDecision
public section

namespace Erdos132.StarQuota
open Erdos132.StarDecision

abbrev Mass := Fin 5 → Nat
@[expose] def sites : List (Fin 8) := [0,1,2,3,4,5,6,7]
@[expose] def marks : List Nat := [1,2,3]
@[expose] def lows : List Nat := [0,1,2,3]

@[expose] def lookup : List Cell → Fin 8 → Option (Fin 5)
  | [], _ => none
  | a::p,x => if a.1=x then some a.2 else lookup p x

@[expose] def count (pred : Fin 8 → Bool) : List (Fin 8) → Nat
  | [] => 0
  | x::xs => (if pred x then 1 else 0) + count pred xs

@[expose] def fixed (p : List Cell) (c : Fin 5) := count (fun x => decide (lookup p x=some c)) sites
@[expose] def free (p : List Cell) := count (fun x => decide (lookup p x=none)) sites
@[expose] def freq (r : Row) (c : Fin 5) := count (fun x => decide (r x=c)) sites
@[expose] def unfilled (p : List Cell) (r : Row) (c : Fin 5) :=
  count (fun x => decide (lookup p x=none) && decide (r x=c)) sites

@[expose] def target (m l : Nat) (c : Fin 5) : Nat :=
  if c.val=4 ∨ c.val=l then m else 10

@[expose] def deficit (base : Mass) (p : List Cell) (m l : Nat) (c : Fin 5) :=
  target m l c - (base c + fixed p c)

@[expose] def need (base : Mass) (p : List Cell) (m l : Nat) :=
  deficit base p m l 0 + deficit base p m l 1 + deficit base p m l 2 +
  deficit base p m l 3 + deficit base p m l 4

@[expose] def possible (base : Mass) (p : List Cell) : Bool :=
  marks.any fun m => lows.any fun l =>
    decide (base 4 + fixed p 4 ≤ m) && decide (need base p m l ≤ free p)

/-- The marked colour uses one to three edges and is least frequent. Every
ordinary colour except the second rare one must occur on at least ten edges. -/
def Candidate (base : Mass) (r : Row) : Prop :=
  ∃ m ∈ marks, ∃ l ∈ lows, base 4 + freq r 4 = m ∧
    ∀ c, target m l c ≤ base c + freq r c

private theorem lookup_agrees {p : List Cell} {r : Row} (fits : Matches p r)
    {x : Fin 8} {c : Fin 5} (h : lookup p x=some c) : r x=c := by
  induction p with
  | nil => simp [lookup] at h
  | cons a p ih =>
    by_cases eq : a.1=x
    · have hc : a.2=c := by simpa [lookup,eq] using h
      exact (congrArg r eq).symm.trans ((fits a (List.mem_cons_self)).trans hc)
    · apply ih (fun e he => fits e (List.mem_cons_of_mem _ he))
      simpa [lookup,eq] using h

private theorem split_count (xs : List (Fin 8)) {p : List Cell} {r : Row}
    (fits : Matches p r) (c : Fin 5) :
    count (fun x => decide (r x=c)) xs =
    count (fun x => decide (lookup p x=some c)) xs +
    count (fun x => decide (lookup p x=none) && decide (r x=c)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : lookup p x with
    | none =>
      by_cases h : r x=c <;> simp [count,eq,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | some d =>
      have hr := lookup_agrees fits eq
      by_cases h : d=c <;> simp [count,eq,hr,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem five : ∀ c : Fin 5, c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by decide

private theorem split_free (p : List Cell) (r : Row) :
    free p = unfilled p r 0 + unfilled p r 1 + unfilled p r 2 + unfilled p r 3 + unfilled p r 4 := by
  unfold free unfilled
  generalize sites = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : lookup p x with
    | none =>
      rcases five (r x) with h|h|h|h|h <;>
        simp [count,eq,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | some c => simp [count,eq,ih]

theorem possible_of_candidate {base : Mass} {r : Row} (real : Candidate base r)
    (p : List Cell) (fits : Matches p r) : possible base p=true := by
  obtain ⟨m,hm,l,hl,marked,heavy⟩ := real
  apply List.any_eq_true.mpr
  refine ⟨m,hm,List.any_eq_true.mpr ⟨l,hl,?_⟩⟩
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  have parts (c : Fin 5) : freq r c = fixed p c + unfilled p r c := split_count sites fits c
  have bounded (c : Fin 5) : deficit base p m l c ≤ unfilled p r c := by
    have h := heavy c
    rw [parts c] at h
    unfold deficit
    omega
  constructor
  · rw [parts 4] at marked
    omega
  · rw [split_free p r]
    unfold need
    have a := bounded 0
    have b := bounded 1
    have c := bounded 2
    have d := bounded 3
    have e := bounded 4
    omega

theorem covered {base : Mass} {r : Row} (candidate : Candidate base r)
    (bank : Array (List Cell)) (tree : Tree) (h : check bank (possible base) [] tree=true) :
    ∃ id cells, bank[id]? = some cells ∧ Matches cells r :=
  root bank (possible base) tree h r (possible_of_candidate candidate)

end Erdos132.StarQuota
#print axioms Erdos132.StarQuota.covered
