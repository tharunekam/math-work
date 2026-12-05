module
prelude
public import UncoloredShift

@[expose] public section
namespace Erdos41.AllPairShifts
open UncoloredShift

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀x∈[a,b,c],P x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

private theorem has_endpoints {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {u v h : Nat} (hu : P u) (hv : P v) (pos : 0<h) (gap : u=v+h)
    (r : Row) (valid : r.valid P h) :
    (u=r.pos.lo ∨ u=r.pos.hi) ∧ (v=r.neg.lo ∨ v=r.neg.hi) := by
  have lag := valid.2.2
  have perm := uniq [r.pos.lo,r.pos.hi,v] [r.neg.lo,r.neg.hi,u]
    (support valid.1.1 valid.1.2.1 hv) (support valid.2.1.1 valid.2.1.2.1 hu) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have one := perm.mem_iff.mpr (show u∈[r.neg.lo,r.neg.hi,u] by simp)
  have two := perm.mem_iff.mp (show v∈[r.pos.lo,r.pos.hi,v] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one two
  omega

private theorem other_valid {P : Nat → Prop} {p : Pair} (ok : p.valid P)
    {u : Nat} (hit : u=p.lo ∨ u=p.hi) :
    P (p.other u) ∧ p.lo+p.hi=u+p.other u := by
  unfold Pair.other
  split <;> rename_i e
  · exact ⟨ok.2.1,by omega⟩
  · exact ⟨ok.1,by omega⟩

private theorem pair_recover {P : Nat → Prop} (p q : Pair)
    (vp : p.valid P) (vq : q.valid P) (u : Nat)
    (pl : u=p.lo ∨ u=p.hi) (ql : u=q.lo ∨ u=q.hi)
    (val : p.lo+p.hi=q.lo+q.hi) : p=q := by
  have sp := vp.2.2
  have sq := vq.2.2
  have lo : p.lo=q.lo := by omega
  have hi : p.hi=q.hi := by omega
  cases p; cases q; simp_all

/-- At an actual single-vertex gap, the common padding vertex is a
complete code for an ordered comparison of unordered positive pairs. -/
theorem padded_injective {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {u v h : Nat} (hu : P u) (hv : P v) (pos : 0<h) (gap : u=v+h)
    (r s : Row) (vr : r.valid P h) (vs : s.valid P h)
    (same : r.pos.other u=s.pos.other u) : r=s := by
  have hr := has_endpoints uniq hu hv pos gap r vr
  have hs := has_endpoints uniq hu hv pos gap s vs
  have rsum := (other_valid vr.1 hr.1).2
  have ssum := (other_valid vs.1 hs.1).2
  have p := pair_recover r.pos s.pos vr.1 vs.1 u hr.1 hs.1 (by omega)
  have rlag := vr.2.2
  have slag := vs.2.2
  have n := pair_recover r.neg s.neg vr.2.1 vs.2.1 v hr.2 hs.2 (by omega)
  cases r; cases s; simp_all

/-- For every positive difference between pair-sum labels, at most as many
comparison records occur as there are vertices in the finite B₃ input. -/
theorem positive_shift_budget (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) {h : Nat} (pos : 0<h)
    (rows : List Row) (distinct : rows.Nodup)
    (valid : ∀r∈rows,r.valid (fun x => x∈vertices) h) : rows.length≤vertices.length := by
  rcases Classical.em (∃u∈vertices,∃v∈vertices,u=v+h) with hit|off
  · obtain ⟨u,hu,v,hv,gap⟩ := hit
    let code := fun r : Row => r.pos.other u
    have nd : (rows.map code).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ distinct
      intro r s hr hs ne he
      exact ne (padded_injective uniq hu hv pos gap r s (valid r hr) (valid s hs) he)
    have cover : (rows.map code)⊆vertices := by
      intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      have vr := valid r hr
      exact (other_valid vr.1 (has_endpoints uniq hu hv pos gap r vr).1).1
    simpa only [List.length_map] using nd.length_le_of_subset cover
  · have cap := sharp_pair_budget vertices uniq pos (fun u v hu hv e => off ⟨u,hu,v,hv,e⟩)
      rows distinct valid
    omega

end Erdos41.AllPairShifts
#print axioms Erdos41.AllPairShifts.padded_injective
#print axioms Erdos41.AllPairShifts.positive_shift_budget
