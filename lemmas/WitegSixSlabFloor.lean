import WitegFiniteAbundance

/-! A finite per-tag lower bound for the six-slab lookahead in Witeg's
`even_abundance.py`, research/erdos1052-cross-suppliers at 034fdec6e.
All candidate and floor definitions below are executable over natural numbers. -/
namespace WitegSixSlabFloor

open WitegFiniteAbundance

/-- The left endpoints of the six half-open slabs covering [L,64L). -/
def slabStarts (L : Nat) : List Nat := [L, 2*L, 4*L, 8*L, 16*L, 32*L]

def sixCandidates (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (slabStarts L).flatMap (fun a => slabCandidates a w tags permit)

/-- A nontrivial tag cost is charged to the least available divisor. -/
def pays (tags : List Nat) (q d : Nat) : Bool :=
  decide (1 < d) && tags.contains q && decide (q ∣ d) &&
    tags.all (fun t => decide (t ∣ d → q ≤ t))

theorem pays_iff {tags : List Nat} {q d : Nat} :
    pays tags q d = true ↔ 1 < d ∧ q ∈ tags ∧ q ∣ d ∧ ∀ t ∈ tags, t ∣ d → q ≤ t := by
  simp [pays, and_assoc, Decidable.imp_iff_not_or]

/-- Initial floor before observing any enumerated donor for this tag. -/
def cutoff (L Z q : Nat) : Nat := min (64*L) (2*q*min L Z - 1)

/-- Minimise over the default cutoff and precisely the enumerated costs paid by q. -/
def tagFloor (L Z w : Nat) (tags : List Nat) (permit : Nat → Bool) (q : Nat) : Nat :=
  let donors := (sixCandidates L w tags permit).filter (fun pair => pays tags q pair.2)
  (donors.map Prod.fst).foldr Nat.min (cutoff L Z q)

private theorem fold_min_base (xs : List Nat) (a : Nat) : xs.foldr Nat.min a ≤ a := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons n ns ih => exact Nat.le_trans (Nat.min_le_right ..) ih

private theorem fold_min_member {xs : List Nat} {a n : Nat} (h : n ∈ xs) :
    xs.foldr Nat.min a ≤ n := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih h)

theorem tagFloor_le_cutoff {L Z w q : Nat} {tags : List Nat} {permit : Nat → Bool} :
    tagFloor L Z w tags permit q ≤ cutoff L Z q := fold_min_base ..

theorem tagFloor_le_candidate {L Z w q p d : Nat} {tags : List Nat} {permit : Nat → Bool}
    (mem : (p,d) ∈ sixCandidates L w tags permit) (charged : pays tags q d = true) :
    tagFloor L Z w tags permit q ≤ p := by
  apply fold_min_member
  exact List.mem_map.mpr ⟨(p,d), List.mem_filter.mpr ⟨mem, charged⟩, rfl⟩

private theorem slab_cover {p L : Nat} (lo : L ≤ p) (hi : p < 64*L) :
    ∃ a ∈ slabStarts L, a ≤ p ∧ p < 2*a := by
  by_cases h1 : p < 2*L
  · exact ⟨L, by simp [slabStarts], lo, h1⟩
  by_cases h2 : p < 4*L
  · exact ⟨2*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h3 : p < 8*L
  · exact ⟨4*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h4 : p < 16*L
  · exact ⟨8*L, by simp [slabStarts], by omega, by omega⟩
  by_cases h5 : p < 32*L
  · exact ⟨16*L, by simp [slabStarts], by omega, by omega⟩
  exact ⟨32*L, by simp [slabStarts], by omega, by omega⟩

private theorem slab_even {L a : Nat} (hL : L % 2 = 0) (ha : a ∈ slabStarts L) : a % 2 = 0 := by
  simp only [slabStarts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A permitted decomposition whose tag cost divides the pool appears in the
unique dyadic slab containing its donor. -/
theorem sixCandidates_complete {L w d i p k : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (hd : 0 < d) (hk : 0 < k)
    (oddPart : (w^i*d) % 2 = 1) (form : p+1 = 2^k * (w^i*d))
    (lo : L ≤ p) (hi : p < 64*L) (allowed : permit p = true)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t) (paid : d ∣ tags.prod) :
    (p,d) ∈ sixCandidates L w tags permit := by
  obtain ⟨a,ha,al,au⟩ := slab_cover lo hi
  exact List.mem_flatMap.mpr ⟨a,ha,slabCandidates_complete (slab_even evenL ha) hw hd hk
    oddPart form al au allowed positive prime paid⟩

/-- A genuine tag-paid donor meets the computed floor if the donors below the
cutoff have the stipulated decomposition. Only that range requires enumeration. -/
theorem tagFloor_sound {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (lo : L ≤ p)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t)
    (inside : p < cutoff L Z q →
      ∃ d i k : Nat, pays tags q d = true ∧ 0 < k ∧ (w^i*d) % 2 = 1 ∧
        p+1 = 2^k * (w^i*d) ∧ permit p = true ∧ d ∣ tags.prod) :
    tagFloor L Z w tags permit q ≤ p := by
  by_cases h : p < cutoff L Z q
  · obtain ⟨d,i,k,hpay,hk,odd,form,allowed,paid⟩ := inside h
    have hd := (pays_iff.mp hpay).1
    have hi := Nat.lt_of_lt_of_le h (Nat.min_le_left ..)
    exact tagFloor_le_candidate (sixCandidates_complete evenL hw (by omega) hk odd form lo hi
      allowed positive prime paid) hpay
  · exact Nat.le_trans tagFloor_le_cutoff (by omega)

/-- An extra factor u at least min(L,Z) places the donor outside the cutoff.
This applies both to an unprocessed ordinary prime and to the repeated prime z. -/
theorem cutoff_le_of_large_factor {L Z q p u : Nat} (hu : min L Z ≤ u)
    (divides : 2*q*u ∣ p+1) : cutoff L Z q ≤ p := by
  have l := Nat.mul_le_mul_left (2*q) hu
  have r := Nat.le_of_dvd (by omega : 0 < p+1) divides
  exact Nat.le_trans (Nat.min_le_right ..) (by omega)

theorem tagFloor_le_of_large_factor {L Z w q p u : Nat} {tags : List Nat} {permit : Nat → Bool}
    (hu : min L Z ≤ u) (divides : 2*q*u ∣ p+1) : tagFloor L Z w tags permit q ≤ p :=
  Nat.le_trans tagFloor_le_cutoff (cutoff_le_of_large_factor hu divides)

/-- The full lower bound used for the individual Euler factor in capacity(). -/
theorem capacity_floor_le {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (lo : L ≤ p) (divides : 2*q ∣ p+1) (floored : tagFloor L Z w tags permit q ≤ p) :
    max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p := by
  have := Nat.le_of_dvd (by omega : 0 < p+1) divides
  omega

/-- Combining the large-factor and represented-decomposition cases proves the
entire per-tag capacity floor, including the universal divisibility bound. -/
theorem covered_capacity_floor {L Z w q p : Nat} {tags : List Nat} {permit : Nat → Bool}
    (evenL : L % 2 = 0) (hw : 2 ≤ w) (lo : L ≤ p)
    (positive : ∀ t ∈ tags, 0 < t)
    (prime : ∀ t ∈ tags, ∀ a, a ∣ t → a=1 ∨ a=t)
    (cover : (∃ u, min L Z ≤ u ∧ 2*q*u ∣ p+1) ∨
      ∃ d i k : Nat, pays tags q d = true ∧ 0 < k ∧ (w^i*d) % 2 = 1 ∧
        p+1 = 2^k * (w^i*d) ∧ permit p = true ∧ d ∣ tags.prod) :
    max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p := by
  rcases cover with ⟨u,hu,divides⟩ | represented
  · exact capacity_floor_le lo (Nat.dvd_trans (Nat.dvd_mul_right (2*q) u) divides)
      (tagFloor_le_of_large_factor hu divides)
  · apply capacity_floor_le lo _ (tagFloor_sound evenL hw lo positive prime (fun _ => represented))
    obtain ⟨d,i,k,hpay,hk,_,form,_,_⟩ := represented
    obtain ⟨b,rfl⟩ := (pays_iff.mp hpay).2.2.1
    cases k with
    | zero => omega
    | succ j =>
      refine ⟨2^j*(w^i*b), ?_⟩
      rw [form, Nat.pow_succ]
      ac_rfl

end WitegSixSlabFloor
