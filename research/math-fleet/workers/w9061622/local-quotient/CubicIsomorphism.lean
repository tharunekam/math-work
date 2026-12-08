module

public import CubicModelTypes
import all CubicCycleBoundary

@[expose] public section

namespace Erdos552.HostCubic

open CubicCycleBoundary

variable {V : Type} {E : V → V → Prop}

/-- A name in the eleven-vertex ambient example. The last name may be absent. -/
private inductive Name where
  | core (i : Fin 4)
  | boundary (b : Fin 6)
  | extra
  deriving DecidableEq

private def code : Name → Nat
  | .core i => i.val
  | .boundary b => 4 + b.val
  | .extra => 10

private def decode (n : Nat) : Name :=
  if ha : n < 4 then .core ⟨n,ha⟩
  else if hb : n < 10 then .boundary ⟨n-4,by omega⟩
  else .extra

private theorem code_decode : ∀ i : Fin 11, code (decode i.val) = i.val := by decide

private theorem decode_code (t : Name) : decode (code t) = t := by
  cases t with
  | core i => exact (by decide : ∀ i : Fin 4, decode (code (.core i)) = .core i) i
  | boundary b => exact (by decide : ∀ b : Fin 6, decode (code (.boundary b)) = .boundary b) b
  | extra => rfl

private def vertex (s : LabelledModel E) (z : V) : Name → V
  | .core i => s.core i
  | .boundary b => s.boundary b
  | .extra => z

private def valid (s : LabelledModel E) (z : V) : Name → Prop
  | .core _ | .boundary _ => True
  | .extra => s.extra = some z

private theorem vertex_inj (s : LabelledModel E) (z : V) (a b : Name)
    (ha : valid s z a) (hb : valid s z b) (h : vertex s z a = vertex s z b) : a = b := by
  cases a with
  | core i =>
    cases b with
    | core j => exact congrArg Name.core (s.core_inj h)
    | boundary b => exact False.elim (s.apart i b h)
    | extra => exact False.elim (s.extra_core z hb i h.symm)
  | boundary a =>
    cases b with
    | core j => exact False.elim (s.apart j a h.symm)
    | boundary b => exact congrArg Name.boundary (s.boundary_inj h)
    | extra => exact False.elim (s.extra_boundary z hb a h.symm)
  | extra =>
    cases b with
    | core j => exact False.elim (s.extra_core z ha j h)
    | boundary b => exact False.elim (s.extra_boundary z ha b h)
    | extra => rfl

private theorem core_table : ∀ i j : Fin 4,
    j = mate i ↔ edge i.val j.val = true := by decide
private theorem incidence_table : ∀ (i : Fin 4) (b : Fin 6),
    incident b i = true ↔ edge i.val (4 + b.val) = true := by decide
private theorem reverse_incidence_table : ∀ (i : Fin 4) (b : Fin 6),
    incident b i = true ↔ edge (4 + b.val) i.val = true := by decide
private theorem boundary_table : ∀ a b : Fin 6,
    entry (cycleRow a) b = true ↔ edge (4 + a.val) (4 + b.val) = true := by decide
private theorem core_extra_table : ∀ i : Fin 4,
    edge i.val 10 = false ∧ edge 10 i.val = false := by decide
private theorem boundary_extra_table : ∀ b : Fin 6,
    (b.val < 2 ↔ edge (4 + b.val) 10 = true) ∧
    (b.val < 2 ↔ edge 10 (4 + b.val) = true) := by decide

private theorem vertex_edges (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) (z : V) (a b : Name) (ha : valid s z a) (hb : valid s z b) :
    E (vertex s z a) (vertex s z b) ↔ edge (code a) (code b) = true := by
  have swap (v w : V) : E v w ↔ E w v := ⟨symm _ _,symm _ _⟩
  cases a with
  | core i =>
    cases b with
    | core j => exact (s.core_edges i j).trans (core_table i j)
    | boundary b => exact (s.incidence i b).trans (incidence_table i b)
    | extra =>
      change E (s.core i) z ↔ edge i.val 10 = true
      rw [(core_extra_table i).1]
      exact ⟨fun h => False.elim (s.extra_core_edges z hb i (symm _ _ h)), fun hf => by cases hf⟩
  | boundary a =>
    cases b with
    | core j => exact (swap _ _).trans ((s.incidence j a).trans (reverse_incidence_table j a))
    | boundary b => exact (s.boundary_edges a b).trans (boundary_table a b)
    | extra => exact (swap _ _).trans ((s.extra_boundary_edges z hb a).trans (boundary_extra_table a).1)
  | extra =>
    cases b with
    | core j =>
      change E z (s.core j) ↔ edge 10 j.val = true
      rw [(core_extra_table j).2]
      exact ⟨fun h => False.elim (s.extra_core_edges z ha j h), fun hf => by cases hf⟩
    | boundary b => exact (s.extra_boundary_edges z ha b).trans (boundary_extra_table b).2
    | extra =>
      change E z z ↔ edge 10 10 = true
      exact ⟨fun h => False.elim (loops z h), fun h => False.elim ((by decide : edge 10 10 ≠ true) h)⟩

private theorem assemble (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) (z : V) (n : Nat) (hn : n ≤ 11)
    (range : ∀ t, code t < n ↔ valid s z t) (unique : ∀ v, s.extra = some v → v = z) :
    IsModel E n := by
  let f (i : Fin n) := vertex s z (decode i.val)
  have ident (i : Fin n) : code (decode i.val) = i.val :=
    code_decode ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  have eligible (i : Fin n) : valid s z (decode i.val) :=
    (range _).1 (by rw [ident i]; exact i.isLt)
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have eq := congrArg code (vertex_inj s z _ _ (eligible i) (eligible j) h)
    simpa only [ident i, ident j] using eq
  · intro v
    have find (t : Name) (h : valid s z t) (eq : vertex s z t = v) : ∃ i, f i = v := by
      refine ⟨⟨code t,(range _).2 h⟩,?_⟩
      change vertex s z (decode (code t)) = v
      rw [decode_code,eq]
    rcases s.cover v with ⟨i,rfl⟩ | ⟨b,rfl⟩ | h
    · exact find (.core i) trivial rfl
    · exact find (.boundary b) trivial rfl
    · obtain rfl := unique v h
      exact find .extra h rfl
  · intro i j
    have adj := vertex_edges s symm loops z _ _ (eligible i) (eligible j)
    simpa only [ident i, ident j] using adj

/-- The named graph is isomorphic to the tabulated ten- or eleven-vertex
model according as the optional vertex is absent or present. -/
theorem labelled_is_model (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) : IsModel E 10 ∨ IsModel E 11 := by
  cases hz : s.extra with
  | none =>
    left
    apply assemble s symm loops (s.core 0) 10 (by decide)
    · intro t
      cases t with
      | core i => simp [code, valid] <;> omega
      | boundary b => simp [code, valid] <;> omega
      | extra => simp [code, valid, hz]
    · intro v h; rw [hz] at h; cases h
  | some z =>
    right
    apply assemble s symm loops z 11 (by decide)
    · intro t
      cases t with
      | core i => simp [code, valid] <;> omega
      | boundary b => simp [code, valid] <;> omega
      | extra => simp [code, valid, hz]
    · intro v h; rw [hz] at h; exact (Option.some.inj h).symm

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.labelled_is_model
