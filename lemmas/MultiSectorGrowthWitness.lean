import Init

namespace MultiSectorGrowthWitness

/-- Fill slots in order. Each full slot takes eight increments, and at most
one slot is partially filled. -/
def slots : Nat → Nat → List Nat
  | 0, _ => []
  | r+1, z => min z 8 :: slots r (z-8)

def entry (j : Nat) : Nat × Nat := (419+702*j, 2400+4021*j)

def tuple (r z : Nat) : List (Nat × Nat) := (slots r z).map entry

private theorem slots_spec (r z : Nat) (hz : z ≤ 8*r) :
    (slots r z).length = r ∧ (slots r z).sum = z ∧ ∀ j ∈ slots r z, j ≤ 8 := by
  induction r generalizing z with
  | zero => simp_all [slots]
  | succ r ih =>
    have hz' : z-8 ≤ 8*r := by omega
    obtain ⟨hlen,hsum,hmem⟩ := ih (z-8) hz'
    have add : min z 8 + (z-8) = z := by omega
    simp [slots,hlen,hsum,add]
    exact ⟨Nat.min_le_right _ _,hmem⟩

set_option exponentiation.threshold 40000 in
private theorem gap_cases : ∀ j : Fin 9, 53^(entry j.val).1 < 2^(entry j.val).2 := by
  decide +kernel

private theorem sums (js : List Nat) :
    ((js.map entry).map Prod.fst).sum = 419*js.length + 702*js.sum ∧
    ((js.map entry).map Prod.snd).sum = 2400*js.length + 4021*js.sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hd,hb⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.length_cons,hd,hb,entry,Nat.mul_add,
      Nat.mul_one]
    omega

/-- The repeated single-weight sectors realize every total increment from zero
through eight times the number of sectors. -/
theorem realizes (r z : Nat) (hz : z ≤ 8*r) :
    (tuple r z).length = r ∧ ((tuple r z).map Prod.fst).sum = 419*r+702*z ∧
    ((tuple r z).map Prod.snd).sum = 2400*r+4021*z ∧
    ∀ s ∈ tuple r z, 53^s.1 < 2^s.2 := by
  obtain ⟨hlen,hsum,hmem⟩ := slots_spec r z hz
  obtain ⟨hd,hb⟩ := sums (slots r z)
  unfold tuple
  refine ⟨by simpa only [List.length_map] using hlen,
    by simpa only [hlen,hsum] using hd, by simpa only [hlen,hsum] using hb, ?_⟩
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  exact gap_cases ⟨j,Nat.lt_succ_of_le (hmem j hj)⟩

theorem exists_at {r z M : Nat} (hM : M=419*r+702*z) (hz : z ≤ 8*r) :
    ∃ xs : List (Nat × Nat), xs.length = r ∧ (xs.map Prod.fst).sum = M ∧
      (xs.map Prod.snd).sum = 2400*r+4021*z ∧ ∀ s ∈ xs, 53^s.1 < 2^s.2 := by
  exact ⟨tuple r z,hM ▸ realizes r z hz⟩

end MultiSectorGrowthWitness
