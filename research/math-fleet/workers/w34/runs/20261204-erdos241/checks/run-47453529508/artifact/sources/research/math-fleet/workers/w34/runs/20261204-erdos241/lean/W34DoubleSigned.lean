import W34R4Difference

namespace W34DoubleSigned

open W34Signed W34SignedFiber

/-- The signed value with repeated positive entry. -/
def doubleSignedValue (p : ℕ × ℕ) : ℤ :=
  2 * (p.1 : ℤ) - (p.2 : ℤ)

/-- Repeated-positive signed values are unique, including the diagonal. -/
theorem doubleSigned_unique
    {A : Finset ℕ} (hB3 : IsB3 A)
    {u v r s : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (hval : 2 * (u : ℤ) - (v : ℤ) = 2 * (r : ℤ) - (s : ℤ)) :
    u = r ∧ v = s := by
  by_cases hvu : v = u
  · subst v
    have hsum : r + r = u + s := by omega
    have hpair := W34Difference.pair_sum_unique hB3 hr hr hu hs hsum
    rcases pair_eq_cases hpair with ⟨hru, hrs⟩ | ⟨hrs, hru⟩
    · exact ⟨hru.symm, hru.symm.trans hrs⟩
    · exact ⟨hru.symm, hru.symm.trans hrs⟩
  · have hsum : u + u + s = r + r + v := by omega
    obtain ⟨hvs, hpair⟩ :=
      signedTriple_unique hB3 hu hu hv hr hr hs hsum hvu hvu
    rcases pair_eq_cases hpair with h | h
    · exact ⟨h.1, hvs⟩
    · exact ⟨h.1, hvs⟩

theorem doubleSignedValue_injOn
    {A : Finset ℕ} (hB3 : IsB3 A) :
    Set.InjOn doubleSignedValue ((A ×ˢ A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  rcases p with ⟨u, v⟩
  rcases q with ⟨r, s⟩
  rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
  rcases Finset.mem_product.mp hq with ⟨hr, hs⟩
  dsimp only [doubleSignedValue] at heq
  obtain ⟨hur, hvs⟩ := doubleSigned_unique hB3 hu hv hr hs heq
  exact Prod.ext hur hvs

/-- The finite image of all repeated-positive signed values. -/
def doubleSignedSet (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image doubleSignedValue

theorem mem_doubleSignedSet
    {A : Finset ℕ} {x : ℤ} :
    x ∈ doubleSignedSet A ↔
      ∃ u ∈ A, ∃ v ∈ A, 2 * (u : ℤ) - (v : ℤ) = x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, huv, hval⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, by simpa [doubleSignedValue] using hval⟩
  · rintro ⟨u, hu, v, hv, hval⟩
    apply Finset.mem_image.mpr
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩,
      by simpa [doubleSignedValue] using hval⟩

theorem card_doubleSignedSet
    {A : Finset ℕ} (hB3 : IsB3 A) :
    (doubleSignedSet A).card = A.card ^ 2 := by
  calc
    (doubleSignedSet A).card = (A ×ˢ A).card :=
      Finset.card_image_of_injOn (doubleSignedValue_injOn hB3)
    _ = A.card ^ 2 := by simp [pow_two]

/-- The diagonal maps each member of A to its integer cast. -/
theorem cast_mem_doubleSignedSet
    {A : Finset ℕ} {u : ℕ} (hu : u ∈ A) :
    (u : ℤ) ∈ doubleSignedSet A := by
  apply mem_doubleSignedSet.mpr
  exact ⟨u, hu, u, hu, by omega⟩

theorem cast_subset_doubleSignedSet (A : Finset ℕ) :
    A.image (fun u : ℕ => (u : ℤ)) ⊆ doubleSignedSet A := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  exact cast_mem_doubleSignedSet hu

theorem doubleSigned_ne_cast_of_ne
    {A : Finset ℕ} (hB3 : IsB3 A)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hvu : v ≠ u) :
    ∀ n ∈ A, 2 * (u : ℤ) - (v : ℤ) ≠ (n : ℤ) := by
  intro n hn
  simpa [two_mul] using
    signedTriple_ne_mem hB3 hu hu hv hn hvu hvu

/-- Outside A, the repeated-positive anchor collapses the two-element
signed-triple fiber to a singleton. -/
theorem tripleFiber_doubleSigned_eq_singleton_of_outside
    {A : Finset ℕ} (hB3 : IsB3 A)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (hx : ∀ n ∈ A, 2 * (u : ℤ) - (v : ℤ) ≠ (n : ℤ)) :
    tripleFiber A (2 * (u : ℤ) - (v : ℤ)) = {((u, u), v)} := by
  have hanchor :
      ((u, u), v) ∈ tripleFiber A (2 * (u : ℤ) - (v : ℤ)) := by
    apply mem_tripleFiber.mpr
    exact ⟨hu, hu, hv, by dsimp only; omega⟩
  rw [W34R4Difference.tripleFiber_eq_pair hB3 hx hanchor]
  simp

theorem card_tripleFiber_doubleSigned_of_outside
    {A : Finset ℕ} (hB3 : IsB3 A)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (hx : ∀ n ∈ A, 2 * (u : ℤ) - (v : ℤ) ≠ (n : ℤ)) :
    (tripleFiber A (2 * (u : ℤ) - (v : ℤ))).card = 1 := by
  rw [tripleFiber_doubleSigned_eq_singleton_of_outside hB3 hu hv hx]
  simp

theorem card_tripleFiber_doubleSigned_of_ne
    {A : Finset ℕ} (hB3 : IsB3 A)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hvu : v ≠ u) :
    (tripleFiber A (2 * (u : ℤ) - (v : ℤ))).card = 1 :=
  card_tripleFiber_doubleSigned_of_outside hB3 hu hv
    (doubleSigned_ne_cast_of_ne hB3 hu hv hvu)

end W34DoubleSigned
