import Std

namespace Erdos64.SmallWitness

/-- Follow an explicit simple route, reserving its original marked vertex for the last edge. -/
def Route (adjacent : Nat → List Nat) (origin current : Nat) (used : List Nat) : List Nat → Prop
  | [] => origin ∈ adjacent current
  | v :: vs => v ∈ adjacent current ∧ v ∉ used ∧ Route adjacent origin v (v :: used) vs

def routeTest (adjacent : Nat → List Nat) (origin current : Nat) (used : List Nat) : List Nat → Bool
  | [] => decide (origin ∈ adjacent current)
  | v :: vs => decide (v ∈ adjacent current) &&
      (decide (v ∉ used) && routeTest adjacent origin v (v :: used) vs)

theorem routeTest_iff (adjacent : Nat → List Nat) (origin current : Nat)
    (used rest : List Nat) : routeTest adjacent origin current used rest = true ↔
    Route adjacent origin current used rest := by
  induction rest generalizing current used with
  | nil => simp [routeTest, Route]
  | cons v vs ih => simp only [routeTest, Route, Bool.and_eq_true, decide_eq_true_eq, ih]

/-- Enumerate only walks through actual neighbors, refusing a repeated vertex. -/
def finish (adjacent : Nat → List Nat) (origin : Nat) : Nat → Nat → List Nat → Bool
  | 0, current, _ => decide (origin ∈ adjacent current)
  | n+1, current, used =>
      (adjacent current).any fun v => decide (v ∉ used) && finish adjacent origin n v (v :: used)

theorem finish_iff (adjacent : Nat → List Nat) (origin steps current : Nat) (used : List Nat) :
    finish adjacent origin steps current used = true ↔
    ∃ rest, rest.length = steps ∧ Route adjacent origin current used rest := by
  induction steps generalizing current used with
  | zero =>
    constructor
    · intro accepted
      change decide (origin ∈ adjacent current) = true at accepted
      exact ⟨[], rfl, of_decide_eq_true accepted⟩
    · rintro ⟨rest, length, route⟩
      cases rest with
      | nil =>
        change origin ∈ adjacent current at route
        exact decide_eq_true route
      | cons v vs => simp at length
  | succ n ih =>
    constructor
    · intro accepted
      obtain ⟨v, edge, ok⟩ := List.any_eq_true.mp accepted
      obtain ⟨fresh, tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨vs, size, route⟩ := (ih v (v :: used)).mp tail
      exact ⟨v :: vs, by simp [size], edge, of_decide_eq_true fresh, route⟩
    · rintro ⟨rest, size, route⟩
      cases rest with
      | nil => simp at size
      | cons v vs =>
        obtain ⟨edge, fresh, tail⟩ := route
        apply List.any_eq_true.mpr
        exact ⟨v, edge, Bool.and_eq_true_iff.mpr ⟨decide_eq_true fresh,
          (ih v (v :: used)).mpr ⟨vs, Nat.succ.inj size, tail⟩⟩⟩

def HasSimpleCycle (adjacent : Nat → List Nat) (order length : Nat) : Prop :=
  ∃ origin, origin < order ∧ ∃ rest, rest.length + 1 = length ∧ Route adjacent origin origin [origin] rest

def search (adjacent : Nat → List Nat) (order extras : Nat) : Bool :=
  (List.range order).any fun origin => finish adjacent origin extras origin [origin]

theorem search_iff (adjacent : Nat → List Nat) (order extras : Nat) :
    search adjacent order extras = true ↔ HasSimpleCycle adjacent order (extras+1) := by
  constructor
  · intro found
    obtain ⟨origin, inside, route⟩ := List.any_eq_true.mp found
    obtain ⟨rest, size, steps⟩ := (finish_iff adjacent origin extras origin [origin]).mp route
    exact ⟨origin, List.mem_range.mp inside, rest, by omega, steps⟩
  · rintro ⟨origin, inside, rest, size, steps⟩
    exact List.any_eq_true.mpr ⟨origin, List.mem_range.mpr inside,
      (finish_iff adjacent origin extras origin [origin]).mpr ⟨rest, by omega, steps⟩⟩

def validGraph (adjacent : Nat → List Nat) (order : Nat) : Bool :=
  (List.range order).all fun u =>
    decide ((adjacent u).Nodup ∧ u ∉ adjacent u) &&
      (adjacent u).all fun v => decide (v < order ∧ u ∈ adjacent v)

theorem validGraph_sound (adjacent : Nat → List Nat) (order : Nat)
    (checked : validGraph adjacent order = true) (u : Nat) (inside : u < order) :
    (adjacent u).Nodup ∧ u ∉ adjacent u ∧ ∀ v ∈ adjacent u, v < order ∧ u ∈ adjacent v := by
  have row := List.all_eq_true.mp checked u (List.mem_range.mpr inside)
  obtain ⟨simple, edges⟩ := Bool.and_eq_true_iff.mp row
  obtain ⟨distinct, irreflexive⟩ := of_decide_eq_true simple
  exact ⟨distinct, irreflexive, fun v member => of_decide_eq_true (List.all_eq_true.mp edges v member)⟩

end Erdos64.SmallWitness
