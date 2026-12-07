module
prelude
public import PairWindowBudget

@[expose] public section
namespace Erdos41.EndpointSignedLabels
open CubicWindowPacking PairWindowBudget

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀x∈[a,b,c],P x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

theorem avoids_site (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (r : Row) (valid : Valid P r) (a : Nat) (ha : P a) : r.signedValue≠(a:Int) := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨hx,hy,hz,_,zx,zy⟩ := valid
  change z≠x at zx
  change z≠y at zy
  intro equal
  change (x:Int)+y-z=a at equal
  have same : [z,x,y].Perm [z,z,a] :=
    unique _ _ (supported hz hx hy) (supported hz hz ha) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have inside := same.cons_inv.mem_iff.mpr (show z∈[z,a] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  omega

/-- One copy of every site and every reduced signed record occupy separate
integer positions. Every selected record is allowed in this shifted window. -/
theorem capacity (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (sites : List Nat) (rows : List Row) (L H : Nat)
    (nd : sites.Nodup) (nr : rows.Nodup)
    (known : ∀a∈sites,P a ∧ L≤a ∧ a≤L+H)
    (valid : ∀r∈rows,Valid P r)
    (room : ∀r∈rows,(L:Int)≤r.signedValue ∧ r.signedValue≤(L:Int)+H) :
    sites.length+rows.length≤H+1 := by
  let vertex (a : Nat) := a-L
  let code (r : Row) := (r.signedValue-L).toNat
  have vn : (sites.map vertex).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    have ka := known a ha
    have kb := known b hb
    change a-L=b-L at eq
    omega
  have rn : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nr
    intro r s hr hs ne eq
    apply ne
    apply PairWindowBudget.injective P unique r s (valid r hr) (valid s hs)
    have a := room r hr
    have b := room s hs
    change (r.signedValue-L).toNat=(s.signedValue-L).toNat at eq
    omega
  have all : (sites.map vertex++rows.map code).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨vn,rn,?_⟩
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    have vr := room r hr
    have va := known a ha
    apply avoids_site P unique r (valid r hr) a va.1
    change a-L=(r.signedValue-L).toNat at eq
    omega
  have sub : sites.map vertex++rows.map code ⊆ List.range (H+1) := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with hv|hr
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      have va := known a ha
      change a-L<H+1
      omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hr
      have vr := room r hr
      change (r.signedValue-L).toNat<H+1
      omega
  simpa only [List.length_append,List.length_map,List.length_range] using all.length_le_of_subset sub

/-- If u,v precede z in endpoint distance on the left, the second signed
orientation has the smallest site as subtrahend. -/
theorem lower_extra {P : Nat → Prop} {u v z H : Nat}
    (hu : P u) (hv : P v) (hz : P z) (uv : u<v) (vz : v<z)
    (fit : v≤H-z) (zh : z≤H) :
    let r : Row := ⟨v,z,u⟩
    Valid P r ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  exact ⟨⟨hv,hz,hu,by omega,by omega,by omega⟩,by change 0≤(v:Int)+z-u; omega,
    by change (v:Int)+z-u≤H; omega⟩

/-- The reflected second orientation has the largest site as subtrahend. -/
theorem upper_extra {P : Nat → Prop} {u v z H : Nat}
    (hu : P u) (hv : P v) (hz : P z) (uv : u<v) (zu : z<u)
    (fit : H-u≤z) (vh : v≤H) :
    let r : Row := ⟨z,u,v⟩
    Valid P r ∧ 0≤r.signedValue ∧ r.signedValue≤(H:Int) := by
  exact ⟨⟨hz,hu,hv,by omega,by omega,by omega⟩,by change 0≤(z:Int)+u-v; omega,
    by change (z:Int)+u-v≤H; omega⟩

end Erdos41.EndpointSignedLabels
#print axioms Erdos41.EndpointSignedLabels.avoids_site
#print axioms Erdos41.EndpointSignedLabels.capacity
#print axioms Erdos41.EndpointSignedLabels.lower_extra
#print axioms Erdos41.EndpointSignedLabels.upper_extra
