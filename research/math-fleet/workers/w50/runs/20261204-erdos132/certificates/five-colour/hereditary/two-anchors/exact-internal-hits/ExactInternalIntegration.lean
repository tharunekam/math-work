import PolygonInternalHitCap
import ExplicitOldSpoke

namespace Erdos132.ExactInternalIntegration
open Erdos132.CircleSpokeTable Erdos132.CircleSpokeGrid
open Erdos132.ExplicitOldSpoke
open scoped Classical

theorem nat_cap (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (large : 3<s.prime) (ht : 0<s.order) (atleast : 2≤s.upper)
    {z : ℂ} (hz : IsPrimitiveRoot z s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) : (hits s.order z x).card≤s.upper := by
  classical
  let V:=(Finset.univ : Finset (Fin s.order)).filter (fun i=>dist x (z^i.val)∈
    (halfSites s.order).image (fun e=>dist 1 (z^e.val)))
  have upper : V.card≤s.upper:=PolygonInternalHitCap.physical s cert large ht atleast hz hg x nc oc _
  let f : ℕ→Fin s.order:=fun j=>⟨j%s.order,Nat.mod_lt _ ht⟩
  refine (Finset.card_le_card_of_injOn f ?_ ?_).trans upper
  · intro i hi
    obtain ⟨hRange,e,pos,small,eq⟩:=Finset.mem_filter.mp hi
    have bound:=Finset.mem_range.mp hRange
    let h : Fin s.order:=⟨e,by omega⟩
    have belongs : h∈halfSites s.order := by
      apply Finset.mem_map.mpr
      refine ⟨⟨e-1,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      change e-1+1=e
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨h,belongs,?_⟩⟩
    simpa [f,h,Nat.mod_eq_of_lt bound] using eq.symm
  · intro i hi j hj eq
    have a:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have b:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    simpa only [f,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using congrArg Fin.val eq

end Erdos132.ExactInternalIntegration
#print axioms Erdos132.ExactInternalIntegration.nat_cap
