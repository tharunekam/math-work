import Lean

namespace DualCoreEndpoint

structure Coordinate where
  mask : Nat
  coefficient : Nat
  required : Nat

def pairWith (coordinates : List Coordinate) (f : Coordinate → Nat) : Nat :=
  match coordinates with
  | [] => 0
  | c :: tail => c.coefficient * f c + pairWith tail f

def trace (mask : Nat) (c : Coordinate) : Nat :=
  if (mask &&& c.mask) = c.mask then 1 else 0

def total : List Nat → Coordinate → Nat
  | [], _ => 0
  | m :: ms, c => trace m c + total ms c

theorem pairWith_zero (cs : List Coordinate) :
    pairWith cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [pairWith, ih]

theorem pairWith_add (cs : List Coordinate) (f g : Coordinate → Nat) :
    pairWith cs (fun c => f c + g c) = pairWith cs f + pairWith cs g := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [pairWith, Nat.mul_add, ih]
    ac_rfl

theorem pairWith_congr (cs : List Coordinate) (f g : Coordinate → Nat)
    (h : ∀ c ∈ cs, f c = g c) : pairWith cs f = pairWith cs g := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : f c = g c := h c (by simp)
    have ht : ∀ d ∈ cs, f d = g d := fun d hd => h d (by simp [hd])
    simp only [pairWith, hc, ih ht]

theorem multiple_rows_zero (cs : List Coordinate) (p : Nat) (rows : List Nat)
    (h : ∀ m ∈ rows, pairWith cs (trace m) % p = 0) :
    pairWith cs (total rows) % p = 0 := by
  induction rows with
  | nil => simpa only [total, pairWith_zero, Nat.zero_mod]
  | cons m rows ih =>
    have hm := h m (by simp)
    have hs : ∀ r ∈ rows, pairWith cs (trace r) % p = 0 :=
      fun r hr => h r (by simp [hr])
    change pairWith cs (fun c => trace m c + total rows c) % p = 0
    rw [pairWith_add, Nat.add_mod, hm, ih hs]
    simp

def validRows (p : Nat) (cs : List Coordinate) : List Nat → Bool
  | [] => true
  | m :: ms => decide (pairWith cs (trace m) % p = 0) && validRows p cs ms

theorem validRows_mem (p : Nat) (cs : List Coordinate) (ms : List Nat) (m : Nat)
    (h : validRows p cs ms = true) (hm : m ∈ ms) :
    pairWith cs (trace m) % p = 0 := by
  induction ms with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [validRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | he
    · subst m
      exact of_decide_eq_true h.1
    · exact ih h.2 he

def checked (p : Nat) (cs : List Coordinate) (allowed : List Nat) : Bool :=
  validRows p cs allowed && decide (pairWith cs Coordinate.required % p ≠ 0)

def realization (cs : List Coordinate) (allowed : List Nat) : Prop :=
  ∃ rows : List Nat, (∀ m ∈ rows, m ∈ allowed) ∧
    ∀ c ∈ cs, total rows c = c.required

theorem certificate_sound (p : Nat) (cs : List Coordinate) (allowed : List Nat)
    (h : checked p cs allowed = true) : ¬ realization cs allowed := by
  simp only [checked, Bool.and_eq_true] at h
  rintro ⟨rows, allowed_rows, counts⟩
  have hz := multiple_rows_zero cs p rows (fun m hm =>
    validRows_mem p cs allowed m h.1 (allowed_rows m hm))
  have he := pairWith_congr cs (total rows) Coordinate.required counts
  rw [he] at hz
  exact (of_decide_eq_true h.2) hz

end DualCoreEndpoint
