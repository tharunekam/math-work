import OMAStatements.S_mo_314229

/-! Weighted separation-path inequalities for the registered oblong dimensions.
Each path follows nonoverlapping intervals in one common coordinate. -/

namespace OblongPacking.WeightedPaths

open OMA.S_mo_314229

variable {ι P Q : Type*}

/-- After the preceding interval ends at `lower`, the following intervals
occur in the given order and end by the outer boundary `side`. -/
def Fits (start length : ι → ℕ) (side : ℕ) : ℕ → List ι → Prop
  | lower, [] => lower ≤ side
  | lower, a :: rest =>
    lower ≤ start a ∧ Fits start length side (start a + length a) rest

theorem path_bound (start length : ι → ℕ) (side lower : ℕ) (path : List ι)
    (h : Fits start length side lower path) :
    lower + (path.map length).sum ≤ side := by
  induction path generalizing lower with
  | nil => simpa [Fits] using h
  | cons a rest ih =>
    obtain ⟨hstart, hrest⟩ := h
    have htail := ih (start a + length a) hrest
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Number of visits to one slot, with no assumption that the path is simple. -/
def visits [DecidableEq ι] : List ι → ι → ℕ
  | [], _ => 0
  | a :: rest, i => (if a = i then 1 else 0) + visits rest i

theorem sum_visits [Fintype ι] [DecidableEq ι] (path : List ι) (length : ι → ℕ) :
    (∑ i, visits path i * length i) = (path.map length).sum := by
  induction path with
  | nil => simp [visits]
  | cons a rest ih =>
    have hone : (∑ i : ι, (if a = i then 1 else 0) * length i) = length a := by
      simp [ite_mul]
    simp only [visits, Nat.add_mul, Finset.sum_add_distrib, hone, ih,
      List.map_cons, List.sum_cons]

def load [Fintype P] [DecidableEq ι] (paths : P → List ι) (weights : P → ℕ) (i : ι) : ℕ :=
  ∑ p, weights p * visits (paths p) i

theorem weighted_lengths [Fintype ι] [DecidableEq ι] [Fintype P]
    (paths : P → List ι) (weights : P → ℕ) (length : ι → ℕ) :
    (∑ i, load paths weights i * length i) =
      ∑ p, weights p * ((paths p).map length).sum := by
  unfold load
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← sum_visits (paths p) length, Finset.mul_sum]
  simp only [Nat.mul_assoc]

theorem tile_bound (h v k : ℕ) (r : Bool) :
    (h + v) * k + min h v ≤ h * wd k r + v * ht k r := by
  cases r
  · change (h + v) * k + min h v ≤ h * (k + 1) + v * k
    rw [Nat.add_mul, Nat.mul_succ]
    have hm := Nat.min_le_left h v
    omega
  · change (h + v) * k + min h v ≤ h * k + v * (k + 1)
    rw [Nat.add_mul, Nat.mul_succ]
    have hm := Nat.min_le_right h v
    omega

/-- Every weighted horizontal and vertical family yields an orientation-free
linear inequality on the assigned short sides. Labels may repeat and path
weights may vanish. The two families may have different finite index types. -/
theorem weighted_path_cut [Fintype ι] [DecidableEq ι] [Fintype P] [Fintype Q]
    (label x y : ι → ℕ) (orientation : ι → Bool) (side : ℕ)
    (horizontal : P → List ι) (vertical : Q → List ι)
    (hWeight : P → ℕ) (vWeight : Q → ℕ)
    (hx : ∀ p, Fits x (fun i => wd (label i) (orientation i)) side 0 (horizontal p))
    (hy : ∀ q, Fits y (fun i => ht (label i) (orientation i)) side 0 (vertical q)) :
    (∑ i, ((load horizontal hWeight i + load vertical vWeight i) * label i
      + min (load horizontal hWeight i) (load vertical vWeight i))) ≤
      ((∑ p, hWeight p) + (∑ q, vWeight q)) * side := by
  let width := fun i => wd (label i) (orientation i)
  let height := fun i => ht (label i) (orientation i)
  have hbound (p : P) : ((horizontal p).map width).sum ≤ side := by
    simpa only [Nat.zero_add] using path_bound x width side 0 (horizontal p) (hx p)
  have vbound (q : Q) : ((vertical q).map height).sum ≤ side := by
    simpa only [Nat.zero_add] using path_bound y height side 0 (vertical q) (hy q)
  calc
    _ ≤ ∑ i, (load horizontal hWeight i * width i + load vertical vWeight i * height i) :=
      Finset.sum_le_sum fun i _ => tile_bound _ _ _ _
    _ = (∑ i, load horizontal hWeight i * width i) +
        (∑ i, load vertical vWeight i * height i) := Finset.sum_add_distrib
    _ = (∑ p, hWeight p * ((horizontal p).map width).sum) +
        (∑ q, vWeight q * ((vertical q).map height).sum) := by
      rw [weighted_lengths, weighted_lengths]
    _ ≤ (∑ p, hWeight p * side) + (∑ q, vWeight q * side) :=
      Nat.add_le_add
        (Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (hbound p))
        (Finset.sum_le_sum fun q _ => Nat.mul_le_mul_left _ (vbound q))
    _ = _ := by simp only [Nat.add_mul, Finset.sum_mul]

#print axioms weighted_path_cut

end OblongPacking.WeightedPaths
