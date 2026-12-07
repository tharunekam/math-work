import Init

namespace Erdos41.LooseSupportAudit

def slots : List (List Int) → Nat
  | [] => 0
  | col :: rest => col.length + slots rest

def overlap : List (List Int) → Nat
  | [] => 0
  | col :: rest => (col.length - 1) + overlap rest

def support : List (List Int) → Nat
  | [] => 0
  | col :: rest => (if col.sum = 0 then 0 else 1) + support rest

private theorem column (col : List Int) (nonzero : ∀ x ∈ col, x ≠ 0) :
    col.length ≤ (if col.sum = 0 then 0 else 1) + 2 * (col.length - 1) := by
  cases col with
  | nil => decide
  | cons x xs =>
    cases xs with
    | nil =>
      have hx := nonzero x (List.mem_cons_self ..)
      simp [hx]
    | cons y ys =>
      simp only [List.length_cons]
      split <;> omega

theorem accounting (cols : List (List Int))
    (nonzero : ∀ col ∈ cols, ∀ x ∈ col, x ≠ 0) :
    slots cols ≤ support cols + 2 * overlap cols := by
  induction cols with
  | nil => decide
  | cons col rest ih =>
    have h₁ := column col (nonzero col (List.mem_cons_self ..))
    have h₂ := ih (fun c hc => nonzero c (List.mem_cons_of_mem _ hc))
    simp only [slots, support, overlap]
    omega

theorem forest (cols : List (List Int)) (k active : Nat)
    (nonzero : ∀ col ∈ cols, ∀ x ∈ col, x ≠ 0)
    (arity : slots cols = (k + 2) * active)
    (loose : overlap cols + 1 ≤ active) :
    k * active + 2 ≤ support cols := by
  have h := accounting cols nonzero
  rw [arity, Nat.add_mul] at h
  omega

#print axioms accounting
#print axioms forest

end Erdos41.LooseSupportAudit
