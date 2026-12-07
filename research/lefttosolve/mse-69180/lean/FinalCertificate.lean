import SourceChecks
import ProjectionChecks
import IncidentChecks

namespace PerkelCertificate

/-- Centers are stored in eighths of an export unit. Divisibility of each
integer coefficient puts every center in the physical golden lattice. -/
def GoldenLattice (m : Model) : Prop :=
  ∀ v ∈ m.centers.toList,
    8 ∣ v.x.a ∧ 8 ∣ v.x.b ∧ 8 ∣ v.y.a ∧ 8 ∣ v.y.b ∧ 8 ∣ v.z.a ∧ 8 ∣ v.z.b

instance (m : Model) : Decidable (GoldenLattice m) := by
  unfold GoldenLattice
  infer_instance

theorem goldenLattice_witness : GoldenLattice witness := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The finite exponent search certifies the rods of this specific model. -/
theorem factorCertificates_witness :
    ∀ j ∈ List.range 171, factorCertificate witness.rods[j]!.nativeFactor8 := by decide

/-- The explicit 57-node witness separates all nonincident solids and realizes
the prescribed contacts between incident solids. -/
theorem solidSafe_witness : SolidSafe witness :=
  ⟨coverage_sound projection_cache_valid projection_coverage_rows,
    attachments_witness, incidents_witness⟩

/-- The Perkel graph has a model on the physical golden lattice with the
catalogue strut geometry and the specified solid contact conditions. -/
theorem exists_perkel_model :
    ∃ m : Model, GoldenLattice m ∧ Combinatorial m ∧ GeometryValid m ∧ SolidSafe m :=
  ⟨witness, goldenLattice_witness, combinatorial_witness, geometryValid_witness, solidSafe_witness⟩

end PerkelCertificate
