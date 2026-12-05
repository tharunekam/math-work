import SixCover
import PlanarCoverLower

namespace W386SixCover

/-- Some family of this many ordered triple colorings meets every prescribed
sign pattern after each of the sixteen choices of deleted label. -/
def HasCover (n : Nat) : Prop :=
  ∃ family : Fin n → W386Planar.Coloring,
    ∀ k : Fin 3, ∀ d : Fin 16, ∃ j, W386Planar.FixedSigns (family j) k d

private theorem extend_cover {m n : Nat} (h : m ≤ n) (base : HasCover m) : HasCover n := by
  obtain ⟨family, cover⟩ := base
  let larger (i : Fin n) : W386Planar.Coloring :=
    if hi : i.val < m then family ⟨i.val, hi⟩ else fun _ _ _ => false
  refine ⟨larger, ?_⟩
  intro k d
  obtain ⟨j, hj⟩ := cover k d
  refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩, ?_⟩
  simpa only [larger, dif_pos j.isLt] using hj

/-- The six integer similarities attain the least possible family size even
when all ordered Boolean triple colorings are allowed as competitors. -/
theorem hasCover_iff (n : Nat) : HasCover n ↔ 6 ≤ n := by
  constructor
  · intro cover
    by_cases enough : 6 ≤ n
    · exact enough
    obtain ⟨family, covers⟩ := extend_cover (n := 5) (by omega) cover
    exact False.elim (W386Planar.five_cannot_cover family covers)
  · intro enough
    exact extend_cover enough ⟨view, six_cover⟩

end W386SixCover
