import Specimen323Support24Binaries
import Specimen323Support24A
import Specimen323Support24B
import Specimen323Support24C

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323.Support24Forest

/-- The 206 checked signed conjunctions obtained from native-support 24 witnesses. -/
def records : List Certificate :=
  Support24Binaries.records ++
  Support24A.records ++
  Support24B.records ++
  Support24C.records

theorem size_records : records.length = 206 := by
  simp only [records, List.length_append, Support24Binaries.size_records, Support24A.size_records, Support24B.size_records, Support24C.size_records]

theorem all_accepted : records.all accepts = true := by
  simp only [records, List.all_append, Support24Binaries.all_accepted, Support24A.all_accepted, Support24B.all_accepted, Support24C.all_accepted]

/-- No displayed conjunction can hold in the bare translation construction with
    its original 109 signed values and capacity 27 on all covering planes. -/
theorem no_signed_conjunction {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
      (∀ x ∈ xs, I.member P x) → xs.length ≤ 27)
    (original : ∀ p ∈ originalSigns, D p.1 = p.2)
    (r : Certificate) (hr : r ∈ records) (extras : ∀ f ∈ r.families, D f.d = f.total) : False :=
  excludes_of_accepts I D C E cover cap original r (List.all_eq_true.mp all_accepted r hr) extras

end PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323.Support24Forest
