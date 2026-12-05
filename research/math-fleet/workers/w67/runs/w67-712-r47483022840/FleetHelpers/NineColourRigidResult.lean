import FleetHelpers.NineColourRigid0
import FleetHelpers.NineColourRigid1
import FleetHelpers.NineColourRigid2
import FleetHelpers.NineColourRigid3
import FleetHelpers.NineColourRigid4
import FleetHelpers.NineColourRigid5
import FleetHelpers.NineColourRigid6
import FleetHelpers.NineColourRigid7
import FleetHelpers.NineColourRigid8
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem safe : labels.all safeAt = true := by
  change [0,1,2,3,4,5,6,7,8].all safeAt = true
  simp [safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7,safe8]

theorem accepted_count : (labels.map sliceCount).sum = 405 := by
  change ([0,1,2,3,4,5,6,7,8].map sliceCount).sum = 405
  simp [count0,count1,count2,count3,count4,count5,count6,count7,count8]

theorem no_four (a b c d : Fin 9) :
    ¬ (edge a b c = true ∧ edge a b d = true ∧ edge a c d = true ∧ edge b c d = true) := by
  intro ⟨h₁,h₂,h₃,h₄⟩
  have ha := List.all_eq_true.mp safe a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  have hc := List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)
  have hd := List.all_eq_true.mp hc d.val (List.mem_range.mpr d.isLt)
  simp [h₁,h₂,h₃,h₄] at hd

theorem all_separated : separated = true := by decide +kernel

/-- Distinct colours disagree as slices of the symmetric triple relation. -/
theorem slice_injective (a b : Fin 9) (different : a ≠ b) :
    ∃ k ∈ labels, ∃ l ∈ labels, edge a k l ≠ edge b k l := by
  have ax := List.all_eq_true.mp all_separated a.val (List.mem_range.mpr a.isLt)
  have bx := List.all_eq_true.mp ax b.val (List.mem_range.mpr b.isLt)
  have ne : a.val ≠ b.val := fun h => different (Fin.ext h)
  have ex : distinguish a b = true := by simpa [ne] using bx
  obtain ⟨k,hk,hh⟩ := List.any_eq_true.mp ex
  obtain ⟨l,hl,hn⟩ := List.any_eq_true.mp hh
  exact ⟨k,hk,l,hl,by simpa using hn⟩
end FleetHelpers.NineColourRigid
