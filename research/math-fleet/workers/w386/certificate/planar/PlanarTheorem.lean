import PlanarGeometry
import PlanarTransfer
import PlanarCoordinates
namespace W386Planar

private theorem fixedOnPoints : ∀ k d, FixedSigns (oriented (x (index k d)) (y (index k d))) k d := by
  decide +kernel

/-- Every one-point restriction of each of the three designated sixteen-position sign
patterns has a realization by fifteen integer planar points in general position. -/
theorem planar_deletion_boundaries (k : Fin 3) (d : Fin 16) :
    ∃ X Y : Point → Int, (∀ a b, a < b → X a < X b) ∧
    (∀ a b c, a < b → b < c → det X Y a b c ≠ 0) ∧
    FixedSigns (oriented X Y) k d ∧ Packet (oriented X Y) ∧
    (∃ a b c d e, NegativeFive (oriented X Y) a b c d e) ∧ ¬ Outcome (oriented X Y) := by
  let i := index k d
  have agree : Agree (model i) (oriented (x i) (y i)) :=
    fun _ _ _ ab bc => model_eq_orientation i ab bc
  obtain ⟨pack,⟨a,b,c,d',e,cap⟩,avoid⟩ := modelProperties i
  exact ⟨x i,y i,(fun _ _ ab => x_strict i ab),(fun _ _ _ ab bc => area_ne_zero i ab bc),
    fixedOnPoints k d,transferPacket agree pack,⟨a,b,c,d',e,transferNegative agree cap⟩,
    transferAvoids agree avoid⟩

/-- Each labeled restriction is realized in general position without six points in convex
position. The geometric conclusion gives three positive integer barycentric weights. -/
theorem planar_deletions_without_convex_six (k : Fin 3) (d : Fin 16) :
    ∃ X Y : Point → Int, (∀ a b, a < b → X a < X b) ∧
      (∀ a b c, a < b → b < c → det X Y a b c ≠ 0) ∧
      FixedSigns (oriented X Y) k d ∧ Packet (oriented X Y) ∧
      (∃ a b c d e, NegativeFive (oriented X Y) a b c d e) ∧
      ¬ Outcome (oriented X Y) ∧
      ∀ (q : Fin 6 → Point), (∀ a b, a < b → q a < q b) →
        ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
          (StrictInterior X Y (q b) (q a) (q c) (q d) ∨
           StrictInterior X Y (q c) (q a) (q b) (q d)) := by
  obtain ⟨X,Y,inc,gp,signs,pack,five,avoids⟩ := planar_deletion_boundaries k d
  exact ⟨X,Y,inc,gp,signs,pack,five,avoids,sixHasInterior X Y gp pack avoids⟩

end W386Planar
