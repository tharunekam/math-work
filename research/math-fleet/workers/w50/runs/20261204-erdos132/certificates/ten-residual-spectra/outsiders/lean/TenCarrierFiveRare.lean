import TenCarrierPhysical

namespace Erdos132.TenResidualExtensions
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem case004b0_five : case004b0.certified=true := by decide +kernel
private theorem case008b0_five : case008b0.certified=true := by decide +kernel
private theorem case014b0_five : case014b0.certified=true := by decide +kernel
private theorem case019b0_five : case019b0.certified=true := by decide +kernel
private theorem case020b0_five : case020b0.certified=true := by decide +kernel
private theorem case020b1_five : case020b1.certified=true := by decide +kernel
private theorem case025b0_five : case025b0.certified=true := by decide +kernel
private theorem case037b0_five : case037b0.certified=true := by decide +kernel
private theorem case060b0_five : case060b0.certified=true := by decide +kernel
private theorem case062b0_five : case062b0.certified=true := by decide +kernel
private theorem case063b0_five : case063b0.certified=true := by decide +kernel
private theorem case066b0_five : case066b0.certified=true := by decide +kernel
private theorem case068b0_five : case068b0.certified=true := by decide +kernel
private theorem case076b0_five : case076b0.certified=true := by decide +kernel
private theorem case095b0_five : case095b0.certified=true := by decide +kernel
private theorem case123b0_five : case123b0.certified=true := by decide +kernel
private theorem case139b0_five : case139b0.certified=true := by decide +kernel
private theorem case153b0_five : case153b0.certified=true := by decide +kernel
private theorem case174b0_five : case174b0.certified=true := by decide +kernel
private theorem case219b0_five : case219b0.certified=true := by decide +kernel
private theorem case226b0_five : case226b0.certified=true := by decide +kernel

theorem direct_bound : models.all Carrier.certified=true := by
  simp only [models,List.all_cons,List.all_nil,case004b0_five,case008b0_five,case014b0_five,case019b0_five,case020b0_five,case020b1_five,case025b0_five,case037b0_five,case060b0_five,case062b0_five,case063b0_five,case066b0_five,case068b0_five,case076b0_five,case095b0_five,case123b0_five,case139b0_five,case153b0_five,case174b0_five,case219b0_five,case226b0_five,Bool.and_self]

/-- Each actual realization of a nontrivial subset of a residual carrier
has at least five canonical rare distances, independently of site ordering. -/
theorem physical_five_rare (c : Carrier) (member : c∈models) {m : Nat}
    (mask : m<2^(c.sites-10)) (extra : 10<(c.selected m).length)
    (A : Finset Plane) (sites : Fin (c.selected m).length ≃ A)
    (values : Fin 8 → ℝ) (separate : Function.Injective values) (positive : ∀ h,0≤values h)
    (measure : ∀ i j, i<j → sqDist (sites i).val (sites j).val=values (c.paint m i j)) :
    5≤(rareDistances A).card := by
  have tested := List.all_eq_true.mp direct_bound c member
  have small := of_decide_eq_true (List.all_eq_true.mp tested m (List.mem_range.mpr mask))
  exact (small extra).trans (transfer c m A sites values separate positive measure)
end Erdos132.TenResidualExtensions
#print axioms Erdos132.TenResidualExtensions.direct_bound
#print axioms Erdos132.TenResidualExtensions.physical_five_rare
