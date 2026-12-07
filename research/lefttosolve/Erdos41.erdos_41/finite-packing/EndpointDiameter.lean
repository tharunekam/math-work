module
prelude
public import OrderedEndpointPacking
public import Init.Data.List.Sort.Lemmas

@[expose] public section
namespace Erdos41.EndpointDiameter
open OrderedEndpointPacking

theorem finite (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (s : List Nat) (H d : Nat) (nd : s.Nodup) (length : s.length=d+1)
    (support : ∀x∈s,P x ∧ x≤H) :
    ∃E : Int,0≤E ∧ 6*(d:Int)^3+3*(d:Int)^2+15*d-6+6*E≤24*(H:Int) ∧
      (0<d → d^3<4*H) := by
  let cmp x y := decide (margin H y≤margin H x)
  let t := s.mergeSort cmp
  have perm : t.Perm s := List.mergeSort_perm s cmp
  have nt := perm.nodup_iff.mpr nd
  have ts : ∀x∈t,P x ∧ x≤H := fun x hx => support x (perm.mem_iff.mp hx)
  have sorted := List.pairwise_mergeSort (le:=cmp) (by
    intro x y z h g
    simp [cmp] at *
    omega) (by intro x y; simp [cmp]; omega) s
  have chronological : t.Pairwise (fun x y => margin H y≤margin H x) :=
    sorted.imp (fun h => of_decide_eq_true h)
  obtain ⟨p⟩ := ordered P H t nt ts chronological
  have room := EndpointSignedLabels.capacity P unique t p.rows 0 H nt p.distinct
    (fun x hx => ⟨(ts x hx).1,Nat.zero_le _,(ts x hx).2⟩)
    (fun r hr => (p.data r hr).1) (fun r hr => by
      obtain ⟨_,lo,hi,_⟩ := p.data r hr
      exact ⟨lo,by simpa using hi⟩)
  have rank := (sizes H t).trans (perm.length_eq.trans length)
  have ri : ((lower H t).length:Int)+(upper H t).length=(d:Int)+1 := by omega
  have rc : 2*((t.length:Int)+(p.rows.length:Int))≤2*((H:Int)+1) := by omega
  refine ⟨p.energy,EndpointColourCount.nonnegative p.counts,
    EndpointColourCount.finite_diameter p.counts ri rc,?_⟩
  intro hp
  have strict := EndpointColourCount.strict p.counts ri (by omega) rc
  have cast : ((d^3:Nat):Int)<((4*H:Nat):Int) := by simpa using strict
  omega

end Erdos41.EndpointDiameter
#print axioms Erdos41.EndpointDiameter.finite
