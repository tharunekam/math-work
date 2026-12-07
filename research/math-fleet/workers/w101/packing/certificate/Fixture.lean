namespace OblongCertificateFixture
open OblongCertificate

private def A : Finset ℕ := {2, 3, 4, 5, 6, 7, 9}

/-- Recamán's seven distinct oblongs in a 16-by-16 square. -/
private def row : ℕ → Entry 0
  | 2 => ⟨0, 9, 8, false⟩
  | 3 => ⟨0, 12, 13, false⟩
  | 4 => ⟨0, 12, 8, true⟩
  | 5 => ⟨0, 7, 10, true⟩
  | 6 => ⟨0, 0, 10, false⟩
  | 7 => ⟨0, 9, 0, true⟩
  | 9 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

private theorem bounds : Bounds 9 A (fun _ => 7) row := by
  unfold Bounds
  decide

private theorem separate : Separated 9 A row := by
  unfold Separated
  decide

private theorem area : (∑ k ∈ A, k * (k+1)) = 16 * 16 := by decide

#print axioms OblongCertificate.ofTables
#print axioms bounds
#print axioms separate
#print axioms area

end OblongCertificateFixture
