import MixedSignedRow

namespace Erdos41.SignedDisplacementLookup

/-- Test the signed displacement a-b in p positive copies minus q negative
copies of the row. The integer difference may be below the bottom of the mask. -/
def hit (row : List Nat) (M p q a b : Nat) : Bool :=
  decide (b ≤ q*M+a) &&
    (MixedSignedRow.table id (fun z => M-z) row p q).testBit (q*M+a-b)

theorem hit_iff (row : List Nat) (M p q a b : Nat) (bound : ∀ z∈row,z≤M) :
    hit row M p q a b = true ↔
      ∃ u v : List Nat, u.length=p ∧ v.length=q ∧
        (∀ z∈u,z∈row) ∧ (∀ z∈v,z∈row) ∧ b+u.sum=a+v.sum := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, MixedSignedRow.table_ok]
  constructor
  · rintro ⟨guard,u,v,hu,hv,su,sv,h⟩
    have comp := MixedSignedRow.complement_sum M v (fun z hz => bound z (sv z hz))
    rw [hv] at comp
    simp only [List.map_id] at h
    exact ⟨u,v,hu,hv,su,sv,by omega⟩
  · rintro ⟨u,v,hu,hv,su,sv,h⟩
    have comp := MixedSignedRow.complement_sum M v (fun z hz => bound z (sv z hz))
    rw [hv] at comp
    refine ⟨by omega,u,v,hu,hv,su,sv,?_⟩
    simp only [List.map_id]
    omega

/-- The same comparison can be read from the transposed lesser-degree cell. -/
theorem transpose (row : List Nat) (M p q a b : Nat) (bound : ∀ z∈row,z≤M) :
    hit row M p q a b=true ↔ hit row M q p b a=true := by
  rw [hit_iff row M p q a b bound, hit_iff row M q p b a bound]
  constructor <;> rintro ⟨u,v,hu,hv,su,sv,h⟩ <;> exact ⟨v,u,hv,hu,sv,su,h.symm⟩

end Erdos41.SignedDisplacementLookup

#print axioms Erdos41.SignedDisplacementLookup.hit_iff
#print axioms Erdos41.SignedDisplacementLookup.transpose
