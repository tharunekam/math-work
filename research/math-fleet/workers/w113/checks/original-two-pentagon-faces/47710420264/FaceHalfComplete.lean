import FaceHalfCoverage
import FaceHalfPhysical
import TubeScheduleCensus

open W113Vega13
namespace VegaFaceHalves.Physical
noncomputable section

private theorem known_schedules :
    VegaCycleTubes.schedules.map Prod.fst = knownCycles := rfl

private theorem known_mask {m : Nat} (hm : m<8192)
    (five : VegaCycleTubes.ScheduleCensus.bitCount m=5)
    (cycle : VegaCycleCensus.inducedCycle m=true) : m∈knownCycles := by
  obtain ⟨schedule,mem,h⟩ :=
    (VegaCycleTubes.ScheduleCensus.original_cycle_iff_scheduled m hm five).mp cycle
  rw [← known_schedules]
  exact List.mem_map.mpr ⟨schedule,mem,h⟩

/-- The original Vega graph has a sparse half on every closed face spanned by two
induced-pentagon weightings and the uniform measure, including coincident cycles. -/
theorem every_two_pentagon_face (c d : Nat) (cs : c<8192) (ds : d<8192)
    (cf : VegaCycleTubes.ScheduleCensus.bitCount c=5)
    (df : VegaCycleTubes.ScheduleCensus.bitCount d=5)
    (cc : VegaCycleCensus.inducedCycle c=true) (dc : VegaCycleCensus.inducedCycle d=true)
    (u a b : ℝ) (hu : 0≤u) (ha : 0≤a) (hb : 0≤b) (h : u+a+b=1) :
    SparseHalf (originalWeight c d u a b) := by
  have hc := known_mask cs cf cc
  have hd := known_mask ds df dc
  rcases Nat.le_total c d with cd | dc'
  · obtain ⟨face⟩ := covers hc hd cd
    exact face_sparse_half face u a b hu ha hb h
  · obtain ⟨face⟩ := covers hd hc dc'
    have hs := face_sparse_half face u b a hu hb ha (by linarith only [h])
    have swapped : originalWeight d c u b a=originalWeight c d u a b := by
      funext v
      unfold originalWeight
      ac_rfl
    rw [swapped] at hs
    exact hs

end
end VegaFaceHalves.Physical
#print axioms VegaFaceHalves.Physical.every_two_pentagon_face
