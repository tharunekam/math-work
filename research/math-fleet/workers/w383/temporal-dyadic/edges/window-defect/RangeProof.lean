prelude
import ActualRange

namespace Rule30ActualRange
def slot (q r : Fin 16) : Fin 256 := ⟨16*q.val+r.val,by omega⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch00 : ∀ r : Fin 16, checksum (age (slot ⟨0,by decide⟩ r))=(slot ⟨0,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch01 : ∀ r : Fin 16, checksum (age (slot ⟨1,by decide⟩ r))=(slot ⟨1,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch02 : ∀ r : Fin 16, checksum (age (slot ⟨2,by decide⟩ r))=(slot ⟨2,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch03 : ∀ r : Fin 16, checksum (age (slot ⟨3,by decide⟩ r))=(slot ⟨3,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch04 : ∀ r : Fin 16, checksum (age (slot ⟨4,by decide⟩ r))=(slot ⟨4,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch05 : ∀ r : Fin 16, checksum (age (slot ⟨5,by decide⟩ r))=(slot ⟨5,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch06 : ∀ r : Fin 16, checksum (age (slot ⟨6,by decide⟩ r))=(slot ⟨6,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch07 : ∀ r : Fin 16, checksum (age (slot ⟨7,by decide⟩ r))=(slot ⟨7,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch08 : ∀ r : Fin 16, checksum (age (slot ⟨8,by decide⟩ r))=(slot ⟨8,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch09 : ∀ r : Fin 16, checksum (age (slot ⟨9,by decide⟩ r))=(slot ⟨9,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch10 : ∀ r : Fin 16, checksum (age (slot ⟨10,by decide⟩ r))=(slot ⟨10,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch11 : ∀ r : Fin 16, checksum (age (slot ⟨11,by decide⟩ r))=(slot ⟨11,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch12 : ∀ r : Fin 16, checksum (age (slot ⟨12,by decide⟩ r))=(slot ⟨12,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch13 : ∀ r : Fin 16, checksum (age (slot ⟨13,by decide⟩ r))=(slot ⟨13,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch14 : ∀ r : Fin 16, checksum (age (slot ⟨14,by decide⟩ r))=(slot ⟨14,by decide⟩ r).val := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem batch15 : ∀ r : Fin 16, checksum (age (slot ⟨15,by decide⟩ r))=(slot ⟨15,by decide⟩ r).val := by
  decide +kernel

theorem table (q r : Fin 16) : checksum (age (slot q r))=(slot q r).val := by
  have q_lt:=q.isLt
  by_cases h0 : q.val=0
  · have z : q=⟨0,by decide⟩ := Fin.ext h0
    rw [z]
    exact batch00 r
  by_cases h1 : q.val=1
  · have z : q=⟨1,by decide⟩ := Fin.ext h1
    rw [z]
    exact batch01 r
  by_cases h2 : q.val=2
  · have z : q=⟨2,by decide⟩ := Fin.ext h2
    rw [z]
    exact batch02 r
  by_cases h3 : q.val=3
  · have z : q=⟨3,by decide⟩ := Fin.ext h3
    rw [z]
    exact batch03 r
  by_cases h4 : q.val=4
  · have z : q=⟨4,by decide⟩ := Fin.ext h4
    rw [z]
    exact batch04 r
  by_cases h5 : q.val=5
  · have z : q=⟨5,by decide⟩ := Fin.ext h5
    rw [z]
    exact batch05 r
  by_cases h6 : q.val=6
  · have z : q=⟨6,by decide⟩ := Fin.ext h6
    rw [z]
    exact batch06 r
  by_cases h7 : q.val=7
  · have z : q=⟨7,by decide⟩ := Fin.ext h7
    rw [z]
    exact batch07 r
  by_cases h8 : q.val=8
  · have z : q=⟨8,by decide⟩ := Fin.ext h8
    rw [z]
    exact batch08 r
  by_cases h9 : q.val=9
  · have z : q=⟨9,by decide⟩ := Fin.ext h9
    rw [z]
    exact batch09 r
  by_cases h10 : q.val=10
  · have z : q=⟨10,by decide⟩ := Fin.ext h10
    rw [z]
    exact batch10 r
  by_cases h11 : q.val=11
  · have z : q=⟨11,by decide⟩ := Fin.ext h11
    rw [z]
    exact batch11 r
  by_cases h12 : q.val=12
  · have z : q=⟨12,by decide⟩ := Fin.ext h12
    rw [z]
    exact batch12 r
  by_cases h13 : q.val=13
  · have z : q=⟨13,by decide⟩ := Fin.ext h13
    rw [z]
    exact batch13 r
  by_cases h14 : q.val=14
  · have z : q=⟨14,by decide⟩ := Fin.ext h14
    rw [z]
    exact batch14 r
  have z : q=⟨15,by decide⟩ := Fin.ext (by change q.val=15; have := q.isLt; omega)
  rw [z]
  exact batch15 r

theorem all_bytes (b : Fin 256) :
    ∃ T : Nat, T ≤ 1306 ∧ ∀ t, Rule30FullWindow.pairs T 0 t=b.val.testBit (t%8) := by
  let q : Fin 16 := ⟨b.val/16,by omega⟩
  let r : Fin 16 := ⟨b.val%16,Nat.mod_lt _ (by decide)⟩
  have eq : slot q r=b := Fin.ext (by dsimp [slot,q,r]; omega)
  refine ⟨age b,age_bound b,?_⟩
  intro t
  have val:=table q r
  rw [eq] at val
  rw [checksum_correct,val]
end Rule30ActualRange
#print axioms Rule30ActualRange.all_bytes
