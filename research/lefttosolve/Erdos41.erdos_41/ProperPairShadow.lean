module
prelude
public import ListTripleBridge
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Omega

@[expose] public section
namespace Erdos41.ProperPairShadow

open ListTripleBridge

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ z ∈ [a,b,c], P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

/-- The signed value of a pair and an outside site determines its pair label. -/
theorem signed_injective {P : Nat → Prop} (hB : Unique P) {a b c d z w : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hz : P z) (hw : P w)
    (za : z ≠ a) (zb : z ≠ b)
    (eq : ((a+b : Nat) : Int)-z = ((c+d : Nat) : Int)-w) : z=w ∧ a+b=c+d := by
  have perm := hB [a,b,w] [c,d,z] (support ha hb hw) (support hc hd hz) rfl rfl (by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega)
  have mem := perm.mem_iff.mpr (show z ∈ [c,d,z] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have zw := mem.resolve_left za |>.resolve_left zb
  exact ⟨zw,by omega⟩

/-- A whole collection of exceptional pair labels, each admitting any
proper witness in a fixed signed palette, has size at most that palette. -/
theorem palette_bound {P : Nat → Prop} (hB : Unique P)
    (labels : List Nat) (distinct : labels.Nodup) (palette : List Int)
    (l r z : Nat → Nat)
    (data : ∀ p ∈ labels, l p+r p=p ∧ P (l p) ∧ P (r p) ∧ P (z p) ∧
      z p ≠ l p ∧ z p ≠ r p ∧ (p : Int)-z p ∈ palette) :
    labels.length ≤ palette.length := by
  let code := fun p : Nat => (p : Int)-z p
  have inj : ∀ p ∈ labels, ∀ q ∈ labels, code p=code q → p=q := by
    intro p hp q hq same
    obtain ⟨sumP,lp,rp,zp,np,mp,_⟩ := data p hp
    obtain ⟨sumQ,lq,rq,zq,_,_,_⟩ := data q hq
    have eq : ((l p+r p : Nat) : Int)-z p = ((l q+r q : Nat) : Int)-z q := by
      simpa only [sumP,sumQ,code] using same
    have h := (signed_injective hB lp rp lq rq zp zq np mp eq).2
    exact sumP.symm.trans (h.trans sumQ)
  have nd : (labels.map code).Nodup := by
    apply List.pairwise_map.mpr
    exact distinct.imp_of_mem (fun hp hq neq eq => neq (inj _ hp _ hq eq))
  have inc : labels.map code ⊆ palette := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,_,_,_,_,inside⟩ := data p hp
    exact inside
  simpa only [List.length_map] using nd.length_le_of_subset inc

end Erdos41.ProperPairShadow
#print axioms Erdos41.ProperPairShadow.palette_bound
