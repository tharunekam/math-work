import MiscYD.AddCombi.Kneser.Kneser
import AngularStabilizer

namespace Erdos132.KneserAngular
open Finset MulAction
open scoped Classical Pointwise

/-- Supply the actual stabilizer and the two finite cardinal conditions for
the angular reconstruction. This invokes the original multiplicative Kneser
proof by Mantas Bakšys and Yaël Dillies. -/
theorem exists_stabilizer (X : Finset ℂˣ) (nonempty : X.Nonempty) :
    ∃(H : Subgroup ℂˣ) (ft : Fintype H), letI:=ft;
      AngularStabilizer.fill H (X/X)=X/X ∧
      2*(AngularStabilizer.fill H X).card≤(X/X).card+Fintype.card H := by
  classical
  let Q:=X/X
  let H:=MulAction.stabilizer ℂˣ (Q:Set ℂˣ)
  obtain ⟨x,hx⟩:=nonempty
  have hQ : Q.Nonempty:=⟨1,mem_div.mpr ⟨x,hx,x,hx,div_self _⟩⟩
  have equality : (Q.mulStab:Set ℂˣ)=(H:Set ℂˣ) := coe_mulStab hQ
  have finH : (H:Set ℂˣ).Finite := by rw [←equality];exact Q.mulStab.finite_toSet
  letI : Fintype H:=finH.fintype
  have carrier_eq : AngularStabilizer.carrier H=Q.mulStab := by
    ext u
    rw [AngularStabilizer.mem_carrier]
    exact (Set.ext_iff.mp equality u).symm
  have inverse : (AngularStabilizer.carrier H)⁻¹=AngularStabilizer.carrier H := by
    ext u
    rw [Finset.mem_inv',AngularStabilizer.mem_carrier,AngularStabilizer.mem_carrier]
    exact H.inv_mem_iff
  have hOrd : Q.mulStab.card=Fintype.card H := by
    rw [←carrier_eq,AngularStabilizer.carrier,card_map,card_univ]
  have smul : AngularStabilizer.fill H Q=Q := by
    rw [AngularStabilizer.fill,carrier_eq,Finset.mulStab_mul]
  have invsize : (X⁻¹*Q.mulStab).card=(AngularStabilizer.fill H X).card := by
    have eq : X⁻¹*Q.mulStab=(AngularStabilizer.fill H X)⁻¹ := by
      rw [AngularStabilizer.fill,mul_inv_rev,inverse,carrier_eq]
    rw [eq,card_inv]
  have products : X*X⁻¹=Q := (div_eq_mul_inv X X).symm
  have doubles : (X*Q.mulStab).card=(AngularStabilizer.fill H X).card := by
    rw [AngularStabilizer.fill,carrier_eq,mul_comm]
  refine ⟨H,inferInstance,smul,?_⟩
  calc
    2*(AngularStabilizer.fill H X).card=(X*Q.mulStab).card+(X⁻¹*Q.mulStab).card := by
      rw [doubles,invsize];omega
    _≤Q.card+Q.mulStab.card := by simpa only [products] using Finset.mul_kneser X X⁻¹
    _=Q.card+Fintype.card H := by rw [hOrd]

end Erdos132.KneserAngular
#print axioms Erdos132.KneserAngular.exists_stabilizer
