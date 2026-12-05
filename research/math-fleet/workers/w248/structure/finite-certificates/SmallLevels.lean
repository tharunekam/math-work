import MatrixCoordinates

namespace MO515077.VerifiedSmallLevels

open OMA.S_mo_515077 MatrixCoordinates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def data3 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,0,0,0,1,2,2,0,
  0,0,0,0,0,0,3,0,0,3,0,0,1,0,0,0,3,2,0,0,0,1,0,2,0,
  0,0,0,3,0,0,2,0,0,3,0,0,3,0,0,3,0,3,0,2,0,0,0,0,3,
  2,0,0,0,3,0]

private def label3 (q : Entries (ZMod 3)) : ℕ :=
  (data3[((q.a.val*3+q.b.val)*3+q.c.val)*3+q.d.val]?).getD 0

private theorem checked3 : Checks label3 := ⟨by decide, by decide, by decide, by decide⟩

private theorem table3 : [count 3 label3 0,count 3 label3 1,count 3 label3 2,count 3 label3 3] =
    [1,4,9,10] := by decide

theorem values3 : [layerSize 3 0,layerSize 3 1,layerSize 3 2,layerSize 3 3] =
    [1,4,9,10] := by
  simpa only [layers checked3] using table3

theorem unimodal3 : ∃ m : ℕ, (∀ d < m, layerSize 3 d ≤ layerSize 3 (d+1)) ∧
    (∀ d ≥ m, layerSize 3 (d+1) ≤ layerSize 3 d) := by
  exact unimodal_of_finite_checks checked3 3 3 (by decide) (by decide) (by decide)

#print axioms values3
#print axioms unimodal3

private def data4 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,1,2,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,1,2,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,4,0,
  0,0,3,0,0,0,1,0,0,0,0,4,0,0,0,0,5,2,0,0,0,0,2,0,0,
  0,0,0,3,0,6,0,0,0,0,0,3,0,1,0,0,2,0,0,0,0,0,0,5,0,
  0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,
  0,4,0,0,0,0,3,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,3,0,5,0,0,0,0,0,0,4,0,4,0,0,0,2,0,0,0,3,
  0,0,0,4,0,0,0,3,0,0,0,3,0,0,4,0,0,5,0,0,2,0,0,0,0,
  0,0,4,0,3,0,0,0,0,0,6,0,3,0,0,0,0,0,3,2,0,0,0,0,5,
  0,0,0,0,4,0]

private def label4 (q : Entries (ZMod 4)) : ℕ :=
  (data4[((q.a.val*4+q.b.val)*4+q.c.val)*4+q.d.val]?).getD 0

private theorem checked4 : Checks label4 := ⟨by decide, by decide, by decide, by decide⟩

private theorem table4 : [count 4 label4 0,count 4 label4 1,count 4 label4 2,count 4 label4 3,count 4 label4 4,count 4 label4 5,count 4 label4 6] =
    [1,4,10,14,11,6,2] := by decide

theorem values4 : [layerSize 4 0,layerSize 4 1,layerSize 4 2,layerSize 4 3,layerSize 4 4,layerSize 4 5,layerSize 4 6] =
    [1,4,10,14,11,6,2] := by
  simpa only [layers checked4] using table4

theorem unimodal4 : ∃ m : ℕ, (∀ d < m, layerSize 4 d ≤ layerSize 4 (d+1)) ∧
    (∀ d ≥ m, layerSize 4 (d+1) ≤ layerSize 4 d) := by
  exact unimodal_of_finite_checks checked4 3 6 (by decide) (by decide) (by decide)

#print axioms values4
#print axioms unimodal4

private def data5 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,3,2,
  0,0,0,0,0,0,0,0,0,0,8,6,7,7,6,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,6,7,7,6,0,0,0,0,0,
  0,0,0,0,0,1,2,3,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,3,0,0,0,0,4,0,0,0,0,4,0,0,0,0,3,0,0,0,
  0,1,0,0,0,0,0,4,0,0,0,0,0,5,0,0,0,0,0,5,2,0,0,0,0,
  0,2,0,0,0,0,0,0,4,0,6,0,0,0,0,0,0,6,0,0,0,0,0,0,3,
  0,2,0,0,0,0,0,0,0,3,0,0,6,0,0,6,0,0,0,0,0,0,0,4,0,
  0,1,0,0,0,2,0,0,0,0,0,0,0,0,5,0,0,0,5,0,0,0,4,0,0,
  0,0,0,9,0,0,0,0,5,0,0,0,0,7,0,0,0,0,7,0,0,0,0,5,0,
  0,0,0,7,0,0,4,0,0,0,0,0,0,0,5,0,0,6,0,0,3,0,0,0,0,
  0,0,0,8,0,0,0,0,0,4,7,0,0,0,0,0,6,0,0,0,0,0,5,0,0,
  0,0,0,8,0,0,0,5,0,0,0,6,0,0,0,7,0,0,0,0,0,0,0,0,4,
  0,0,0,7,0,3,0,0,0,0,0,0,6,0,0,0,0,0,0,5,0,4,0,0,0,
  0,0,9,0,0,0,0,5,0,0,0,0,7,0,0,0,0,7,0,0,0,0,5,0,0,
  0,0,7,0,0,0,0,0,0,4,0,5,0,0,0,0,0,0,6,0,3,0,0,0,0,
  0,0,8,0,0,0,4,0,0,0,7,0,0,0,0,0,0,0,0,6,0,0,0,5,0,
  0,0,8,0,0,0,0,0,5,0,0,0,0,0,6,7,0,0,0,0,0,4,0,0,0,
  0,0,7,0,0,3,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,0,0,0,4,
  0,0,0,0,2,0,0,0,0,3,0,0,0,0,4,0,0,0,0,4,0,0,0,0,3,
  0,0,0,0,3,0,0,0,4,0,0,0,5,0,0,0,5,0,0,0,2,0,0,0,0,
  0,0,0,0,4,0,0,4,0,0,6,0,0,0,0,0,0,0,6,0,0,3,0,0,0,
  0,0,0,0,4,0,3,0,0,0,0,0,0,6,0,6,0,0,0,0,0,0,4,0,0,
  0,0,0,0,3,2,0,0,0,0,0,5,0,0,0,0,0,5,0,0,0,0,0,4,0]

private def label5 (q : Entries (ZMod 5)) : ℕ :=
  (data5[((q.a.val*5+q.b.val)*5+q.c.val)*5+q.d.val]?).getD 0

private theorem checked5 : Checks label5 := ⟨by decide, by decide, by decide, by decide⟩

private theorem table5 : [count 5 label5 0,count 5 label5 1,count 5 label5 2,count 5 label5 3,count 5 label5 4,count 5 label5 5,count 5 label5 6,count 5 label5 7,count 5 label5 8,count 5 label5 9] =
    [1,4,11,18,22,20,20,16,6,2] := by decide

theorem values5 : [layerSize 5 0,layerSize 5 1,layerSize 5 2,layerSize 5 3,layerSize 5 4,layerSize 5 5,layerSize 5 6,layerSize 5 7,layerSize 5 8,layerSize 5 9] =
    [1,4,11,18,22,20,20,16,6,2] := by
  simpa only [layers checked5] using table5

theorem unimodal5 : ∃ m : ℕ, (∀ d < m, layerSize 5 d ≤ layerSize 5 (d+1)) ∧
    (∀ d ≥ m, layerSize 5 (d+1) ≤ layerSize 5 d) := by
  exact unimodal_of_finite_checks checked5 4 9 (by decide) (by decide) (by decide)

#print axioms values5
#print axioms unimodal5

end MO515077.VerifiedSmallLevels
