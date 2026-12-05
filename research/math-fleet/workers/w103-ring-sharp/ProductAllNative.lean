import RingCoreNative
import BoundaryRingExact

namespace Ramsey552.ProductAllNative
open BoundaryRingExact
variable (F:Type u) [Field F] [Fintype F]

/-- The product-ring lower bound is exact also at all field orders below nine. -/
theorem maximum : Feasible (ProductRing F) (Fintype.card F+1) ∧
    ∀ k,Feasible (ProductRing F) k→k≤Fintype.card F+1 := by
  refine ⟨BoundaryRingExact.lower F,?_⟩
  have size : Fintype.card (ProductRing F)=2*Fintype.card F := by simp [ProductRing,Fintype.card_prod]
  have bad : ¬IsField (ProductRing F) := by
    intro field
    have nz:((0,1):ProductRing F)≠0 := fun h=>one_ne_zero (congrArg Prod.snd h)
    obtain ⟨b,h⟩:=field.mul_inv_cancel nz
    have eq:=congrArg Prod.fst h
    change (0:ZMod 2)*b.1=1 at eq
    simpa only [zero_mul,zero_ne_one] using eq
  intro k realized
  have h:UniversalRingBound.Feasible (ProductRing F) (Fintype.card (ProductRing F)) k := realized
  have bound:=(RingCoreNative.upper bad).1 k h
  have other:Fintype.card (ProductRing F)≠9:=by omega
  rw [if_neg other,size] at bound
  omega

#print axioms maximum
end Ramsey552.ProductAllNative
