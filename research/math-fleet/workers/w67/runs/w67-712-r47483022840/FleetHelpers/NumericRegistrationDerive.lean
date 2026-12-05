import FleetHelpers.NumericRegistration

namespace FleetHelpers.NumericRegistration

open FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies FleetHelpers.MaskRenaming
open FleetHelpers.RegisteredLinks FleetHelpers.RegistrationBasis FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases

theorem permFn_bijective (n : Nat) (p : List Nat) (hp : p.Perm (List.range (n+1))) :
    Function.Bijective (permFn n p) := by
  have len : p.length = n+1 := by simpa using hp.length_eq
  have nodup : p.Nodup := hp.nodup_iff.mpr List.nodup_range
  constructor
  · intro a b h
    have ha : a.val < p.length := len.symm ▸ a.isLt
    have hb : b.val < p.length := len.symm ▸ b.isLt
    have vals := congrArg Fin.val h
    rw [permFn_val n p hp a,permFn_val n p hp b] at vals
    apply Fin.ext
    apply (List.getElem_inj nodup).mp
    simpa [ha,hb] using vals
  · intro y
    have mem : y.val ∈ p := hp.mem_iff.mpr (List.mem_range.mpr y.isLt)
    obtain ⟨i,hi,eqi⟩ := List.mem_iff_getElem.mp mem
    have h : i < n+1 := len ▸ hi
    refine ⟨⟨i,h⟩,Fin.ext ?_⟩
    rw [permFn_val n p hp]
    simpa [hi] using eqi

theorem registered_of_numeric (id : CaseID) (basis : Basis (stage id).vertices)
    (coherent : ∀ r ∈ (stage id).maps,
      Coherent (stage id).vertices (stage id).base r.link r.target r.permutation) :
    Registered (stage id) := by
  apply assemble _ basis
  intro r hr
  obtain ⟨_,geometry⟩ := (checked id).2.2.2.2 r hr
  exact reflect _ r geometry.1 (permFn_bijective _ _ geometry.1) (coherent r hr)

#print axioms registered_of_numeric
end FleetHelpers.NumericRegistration
