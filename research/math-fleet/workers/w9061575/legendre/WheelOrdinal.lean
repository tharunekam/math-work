import WheelData

namespace A257926Finite.Legendre.WheelOrdinal

private theorem rough_subset {x y d : ℕ} (h : x ≤ y) : roughSet x d ⊆ roughSet y d := by
  intro m hm
  obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp hm
  exact mem_rough.mpr ⟨hm1, le_trans hmx h, hg⟩

theorem monotone (d : ℕ) : Monotone (fun x => phi x d) := by
  intro x y h
  exact Finset.card_le_card (rough_subset h)

private theorem equal_sets {x y d : ℕ} (h : phi x d = phi y d) : roughSet x d = roughSet y d := by
  rcases le_total x y with hxy | hyx
  · exact Finset.eq_of_subset_of_card_le (rough_subset hxy) h.ge
  · exact (Finset.eq_of_subset_of_card_le (rough_subset hyx) h.le).symm

private theorem nested (x : ℕ) {d e : ℕ} (hd : d ≤ e) :
    roughSet x e = (roughSet x d).filter (Good e) := by
  ext m
  rw [Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp h
    exact ⟨mem_rough.mpr ⟨hm1, hmx, fun q hp hq => lt_of_le_of_lt hd (hg q hp hq)⟩, hg⟩
  · rintro ⟨h, hg⟩
    obtain ⟨hm1, hmx, _⟩ := mem_rough.mp h
    exact mem_rough.mpr ⟨hm1, hmx, hg⟩

/-- All larger sieve cutoffs are constant along a fiber of a smaller survivor count. -/
theorem transport {x y d e : ℕ} (hd : d ≤ e) (h : phi x d = phi y d) : phi x e = phi y e := by
  have hr := equal_sets h
  unfold phi
  rw [nested x hd, nested y hd, hr]

theorem from_wheel {x y e : ℕ} (hd : cutoff 0 ≤ e) (h : wheel x = wheel y) : phi x e = phi y e := by
  rw [wheel_correct x, wheel_correct y] at h
  exact transport hd h

theorem wheel_mono : Monotone wheel := by
  intro x y h
  rw [wheel_correct x, wheel_correct y]
  exact monotone (cutoff 0) h

end A257926Finite.Legendre.WheelOrdinal
