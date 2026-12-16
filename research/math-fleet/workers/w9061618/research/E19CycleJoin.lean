/-! The join of two induced 5-cycles cannot be the intersection graph of
ten large lines of support twelve under the Erdős 19 pair-loss budget.
A point carries two five-bit incidence masks, one for each cycle factor. -/
namespace E19CycleJoin

abbrev Mask := Fin 32
abbrev Site := Mask × Mask

def bit (m : Mask) (i : Fin 5) : Nat := if m.val.testBit i.val then 1 else 0
def five (f : Fin 5 → Nat) := f 0 + f 1 + f 2 + f 3 + f 4
def edge (m : Mask) (i : Fin 5) := bit m i * bit m (i + 1)
def noDiagonal (m : Mask) := ∀ i : Fin 5, bit m i * bit m (i + 2) = 0
instance (m : Mask) : Decidable (noDiagonal m) := inferInstanceAs (Decidable (∀ _i : Fin 5, _))
def present (m : Mask) : Nat := if m = 0 then 0 else 1
def inside (m : Mask) (n : Nat) := if m = 0 then 0 else n
def occupied (p : Site) : Nat := if p.1 = 0 ∧ p.2 = 0 then 0 else 1

def total (points : List Site) (f : Site → Nat) : Nat :=
  (points.map f).sum

private theorem add (s : List Site) (f g : Site → Nat) :
    total s (fun p => f p + g p) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [total] at ih ⊢; omega

private theorem mono (s : List Site) (f g : Site → Nat) (bound : ∀ p ∈ s, f p ≤ g p) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons p s ih =>
    have here := bound p List.mem_cons_self
    have tail := ih (fun x h => bound x (List.mem_cons_of_mem _ h))
    simp [total] at tail ⊢
    omega

private theorem five_total (s : List Site) (f : Site → Fin 5 → Nat) :
    total s (fun p => five (f p)) = five (fun i => total s (fun p => f p i)) := by
  unfold five
  simp only [add]

private theorem diagonal_identity :
    ∀ m : Mask, noDiagonal m → five (bit m) = present m + five (edge m) := by decide +kernel

private theorem hit_bound :
    ∀ m : Mask, ∀ b : Bool, noDiagonal m →
      five (fun i => bit m i * (if b then 1 else 0)) ≤
      inside m (if b then 1 else 0) + inside m (if b then 1 else 0) := by decide +kernel

private theorem union_bound :
    ∀ a b : Mask, occupied (a,b) + five (fun j => inside a (bit b j)) ≤
      present a + five (bit b) := by decide +kernel

/-- Each of the first five lines is a triple. Their intersection graph is a
5-cycle: each neighbor pair meets once and all nonneighbors are disjoint.
Every second-factor line meets all five triples. A total of at most sixteen
incidences on the second factor then forces total support at most eleven. -/
theorem support_le_eleven (s : List Site)
    (triples : ∀ i, total s (fun p => bit p.1 i) = 3)
    (neighbors : ∀ i, total s (fun p => edge p.1 i) = 1)
    (cycle : ∀ p ∈ s, noDiagonal p.1)
    (join : ∀ i j, 1 ≤ total s (fun p => bit p.1 i * bit p.2 j))
    (budget : total s (fun p => five (bit p.2)) ≤ 16) :
    total s occupied ≤ 11 := by
  have weights : total s (fun p => five (bit p.1)) = 15 := by rw [five_total]; simp [five,triples]
  have edges : total s (fun p => five (edge p.1)) = 5 := by rw [five_total]; simp [five,neighbors]
  have point (p) (hp : p ∈ s) := diagonal_identity p.1 (cycle p hp)
  have left := mono s (fun p => five (bit p.1)) (fun p => present p.1 + five (edge p.1))
    (fun p hp => Nat.le_of_eq (point p hp))
  have right := mono s (fun p => present p.1 + five (edge p.1)) (fun p => five (bit p.1))
    (fun p hp => Nat.le_of_eq (point p hp).symm)
  rw [add,weights,edges] at left right
  have support : total s (fun p => present p.1) = 10 := by omega
  have three (j : Fin 5) : 3 ≤ total s (fun p => inside p.1 (bit p.2 j)) := by
    have cap := mono s (fun p => five (fun i => bit p.1 i * bit p.2 j))
      (fun p => inside p.1 (bit p.2 j) + inside p.1 (bit p.2 j))
      (fun p hp => hit_bound p.1 (p.2.val.testBit j.val) (cycle p hp))
    rw [five_total,add] at cap
    simp only [five] at cap
    have h0 := join 0 j
    have h1 := join 1 j
    have h2 := join 2 j
    have h3 := join 3 j
    have h4 := join 4 j
    omega
  have bound := mono s (fun p => occupied p + five (fun j => inside p.1 (bit p.2 j)))
    (fun p => present p.1 + five (bit p.2)) (fun p _ => union_bound p.1 p.2)
  rw [add,add,five_total,support] at bound
  simp only [five] at bound budget
  have h0 := three 0
  have h1 := three 1
  have h2 := three 2
  have h3 := three 3
  have h4 := three 4
  omega

end E19CycleJoin
#print axioms E19CycleJoin.support_le_eleven
