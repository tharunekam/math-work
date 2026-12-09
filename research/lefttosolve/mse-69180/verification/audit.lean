import FinalCertificate

example : ∃ m : PerkelCertificate.Model,
    PerkelCertificate.GoldenLattice m ∧ PerkelCertificate.Combinatorial m ∧ PerkelCertificate.GeometryValid m ∧
      PerkelCertificate.SolidSafe m := PerkelCertificate.exists_perkel_model

#print axioms PerkelCertificate.factorCertificates_witness
#print axioms PerkelCertificate.catalog_valid
#print axioms PerkelCertificate.combinatorial_witness
#print axioms PerkelCertificate.geometryValid_witness
#print axioms PerkelCertificate.projection_cache_valid
#print axioms PerkelCertificate.projection_coverage_rows
#print axioms PerkelCertificate.attachments_witness
#print axioms PerkelCertificate.incidents_witness
#print axioms PerkelCertificate.exists_perkel_model
