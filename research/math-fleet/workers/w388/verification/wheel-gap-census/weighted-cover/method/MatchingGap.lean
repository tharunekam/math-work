prelude
import Init.Omega
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

namespace WheelMatchingGap

abbrev Stage := Nat × List (List Nat)

def stepOK (cur : List (List Nat)) (p : Nat) (next : List (List Nat)) : Bool :=
  cur.all fun u => (List.range p).all fun r =>
    next.any fun v => v.all fun i => u.contains i && i % p != r

def certified (cur : List (List Nat)) : List Stage → Bool
  | [] => cur.all fun u => !u.isEmpty
  | (p, next) :: tail => stepOK cur p next && certified next tail

private theorem step_sound {cur next : List (List Nat)} {p r : Nat} {u : List Nat}
    (valid : stepOK cur p next = true) (hu : u ∈ cur) (hr : r < p) :
    ∃ v ∈ next, ∀ i ∈ v, i ∈ u ∧ i % p ≠ r := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp valid u hu) r (List.mem_range.mpr hr)
  obtain ⟨v, hv, property⟩ := List.any_eq_true.mp h
  refine ⟨v, hv, ?_⟩
  intro i hi
  simpa using List.all_eq_true.mp property i hi

/-- A lower family at each step retains a point against every legal choice of residue. -/
theorem certificate_sound (layers : List Stage) {cur : List (List Nat)}
    (ok : certified cur layers = true) (choose : Nat → Nat)
    (legal : ∀ t ∈ layers, choose t.1 < t.1) {u : List Nat} (hu : u ∈ cur) :
    ∃ i ∈ u, ∀ t ∈ layers, i % t.1 ≠ choose t.1 := by
  induction layers generalizing cur u with
  | nil =>
    have nonempty := List.all_eq_true.mp ok u hu
    cases u with
    | nil => contradiction
    | cons a rest => exact ⟨a, by simp, by simp⟩
  | cons t tail ih =>
    rcases t with ⟨p, next⟩
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v, hv, inside⟩ := step_sound first hu (legal (p,next) (by simp))
    obtain ⟨i, hi, later⟩ := ih rest (fun t ht => legal t (by simp [ht])) hv
    obtain ⟨old, missed⟩ := inside i hi
    refine ⟨i, old, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · subst t
      exact missed
    · exact later t h

def fixed : List (Nat × Nat) := [(2,1),(3,2),(5,3),(7,3),(29,6),(31,5),(37,3)]
def primes : List Nat := [11,13,17,19,23]
def points : List Nat := [0,4,12,16,22,30,34,42]

theorem actual_holes :
    (List.range 43).filter (fun i => fixed.all fun (p,r) => i % p != r) = points := by
  decide

def layers : List Stage := [
  (11,[[0,4,12,16,22,30,34],[0,4,16,22,30,42],[0,4,12,16,22,34,42],[4,12,16,30,34,42],[0,4,12,22,30,34,42],[0,12,16,22,30,34,42]]),
  (13,[[0,4,22,30],[0,4,12,22,34],[0,12,16,22,34],[4,12,30,34],[0,12,22,30,34],[0,16,22,42],[0,4,16,30,42],[4,12,16,30,42],[4,16,22,30,42],[12,16,34,42],[0,12,22,34,42],[4,16,30,34,42]]),
  (17,[[0,4,22],[4,12,22],[0,16,22],[12,16,22],[0,4,30],[4,12,30],[0,22,30],[4,22,30],[12,22,30],[4,12,34],[12,16,34],[0,12,22,34],[4,30,34],[12,30,34],[0,16,42],[12,16,42],[0,22,42],[12,22,42],[16,22,42],[4,16,30,42],[12,34,42],[16,34,42]]),
  (19,[[0,4],[4,12],[0,16],[12,16],[0,22],[4,22],[12,22],[16,22],[0,30],[4,30],[12,30],[16,30],[22,30],[4,34],[12,34],[16,34],[30,34],[0,42],[12,42],[16,42],[22,42],[34,42]]),
  (23,[[0],[4],[12],[16],[22],[30],[34],[42]])
]

private theorem accepted : certified [points] layers = true := by decide

/-- The exact five free primes cannot cover the interval after the seven fixed choices. -/
theorem integral_obstruction (choose : Nat → Nat) (legal : ∀ p ∈ primes, choose p < p) :
    ∃ i, i < 43 ∧ (∀ t ∈ fixed, i % t.1 ≠ t.2) ∧
      ∀ p ∈ primes, i % p ≠ choose p := by
  have keys : layers.map Prod.fst = primes := rfl
  obtain ⟨i, hpoints, missed⟩ := certificate_sound layers accepted choose
    (fun t ht => legal t.1 (keys ▸ List.mem_map_of_mem ht)) (u := points) (by simp)
  rw [← actual_holes] at hpoints
  obtain ⟨hsize, hfixed⟩ := List.mem_filter.mp hpoints
  refine ⟨i, List.mem_range.mp hsize, ?_, ?_⟩
  · intro t ht
    simpa using List.all_eq_true.mp hfixed t ht
  · intro p hp
    rw [← keys] at hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact missed t ht

def mass (w : Nat → Nat) (u : List Nat) : Nat := (u.map w).sum

def classMass (w : Nat → Nat) (p r : Nat) : Nat :=
  mass w (points.filter fun i => i % p == r)

/-- Two unit-denominator halves for each free prime cover every hole exactly twice. -/
theorem double_fractional_cover (w : Nat → Nat) :
    2 * mass w points =
      (classMass w 11 0 + classMass w 11 1) +
      (classMass w 13 4 + classMass w 13 3) +
      (classMass w 17 0 + classMass w 17 12) +
      (classMass w 19 4 + classMass w 19 16) +
      (classMass w 23 22 + classMass w 23 7) := by
  change 2 * (w 0 + (w 4 + (w 12 + (w 16 + (w 22 + (w 30 + (w 34 + (w 42 + 0)))))))) = _
  change _ = ((w 0 + (w 22 + 0)) + (w 12 + (w 34 + 0))) +
    ((w 4 + (w 30 + 0)) + (w 16 + (w 42 + 0))) +
    ((w 0 + (w 34 + 0)) + (w 12 + 0)) +
    ((w 4 + (w 42 + 0)) + (w 16 + 0)) + ((w 22 + 0) + (w 30 + 0))
  omega

/-- The strict weighted terminal criterion fails for every natural-valued weighting. -/
theorem all_weights_below_capacity (w cap : Nat → Nat)
    (bounded : ∀ p ∈ primes, ∀ r < p, classMass w p r ≤ cap p) :
    mass w points ≤ (primes.map cap).sum := by
  have h := double_fractional_cover w
  have h11_0 := bounded 11 (by decide) 0 (by decide)
  have h11_1 := bounded 11 (by decide) 1 (by decide)
  have h13_4 := bounded 13 (by decide) 4 (by decide)
  have h13_3 := bounded 13 (by decide) 3 (by decide)
  have h17_0 := bounded 17 (by decide) 0 (by decide)
  have h17_12 := bounded 17 (by decide) 12 (by decide)
  have h19_4 := bounded 19 (by decide) 4 (by decide)
  have h19_16 := bounded 19 (by decide) 16 (by decide)
  have h23_22 := bounded 23 (by decide) 22 (by decide)
  have h23_7 := bounded 23 (by decide) 7 (by decide)
  change _ ≤ cap 11 + (cap 13 + (cap 17 + (cap 19 + (cap 23 + 0))))
  omega

#print axioms certificate_sound
#print axioms actual_holes
#print axioms integral_obstruction
#print axioms double_fractional_cover
#print axioms all_weights_below_capacity

end WheelMatchingGap
