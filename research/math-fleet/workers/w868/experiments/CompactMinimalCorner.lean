module
public import Mathlib.Topology.Algebra.Semigroup

@[expose] public section

namespace W868.CompactCorner

open Set

/-- At a suitable idempotent, every element sandwiched by that idempotent has
a two-sided inverse inside the same corner. Only right translations need be continuous. -/
theorem exists_local_inverses {M : Type*} [Semigroup M] [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [Nonempty M] (ct : ∀ a : M, Continuous (· * a)) :
    ∃ e : M, e * e = e ∧ ∀ a : M, ∃ b : M,
      e * b = b ∧ b * e = b ∧ b * a * e = e ∧ e * a * b = e := by
  let ideals : Set (Set M) := {L | IsClosed L ∧ L.Nonempty ∧ ∀ a x, x ∈ L → a*x ∈ L}
  have minimal : ∃ L, Minimal (· ∈ ideals) L := by
    apply zorn_superset
    intro chain sub ordered
    refine ⟨⋂₀ chain, ⟨isClosed_sInter (fun t ht => (sub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · obtain rfl | nonempty := chain.eq_empty_or_nonempty
      · simpa only [sInter_empty] using (univ_nonempty : (univ : Set M).Nonempty)
      let _ : Nonempty chain := nonempty.coe_sort
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (by
          intro x hx y hy
          rcases eq_or_ne x y with rfl | ne
          · exact ⟨x,hx,Subset.rfl,Subset.rfl⟩
          · rcases ordered hx hy ne with h | h
            · exact ⟨x,hx,Subset.rfl,h⟩
            · exact ⟨y,hy,h,Subset.rfl⟩) (fun _ ht => (sub ht).2.1)
        (fun _ ht => (sub ht).1.isCompact) (fun _ ht => (sub ht).1)
    · intro a x hx t ht
      exact (sub ht).2.2 a x (hx t ht)
  obtain ⟨L,minL⟩ := minimal
  obtain ⟨closed,nonempty,mul_mem⟩ := minL.prop
  have all (v : M) (hv : v ∈ L) : (fun t : M => t*v) '' L = L := by
    apply minL.eq_of_subset
    · refine ⟨(ct v).isClosedMap _ closed,nonempty.image _,?_⟩
      rintro a _ ⟨x,hx,rfl⟩
      exact ⟨a*x,mul_mem a x hx,mul_assoc a x v⟩
    · rintro _ ⟨x,_,rfl⟩
      exact mul_mem x v hv
  obtain ⟨e,he,idempotent⟩ := exists_idempotent_in_compact_subsemigroup ct L nonempty
    closed.isCompact (fun a _ x hx => mul_mem a x hx)
  have right (v : M) (hv : v ∈ L) : v*e = v := by
    rw [← all e he] at hv
    obtain ⟨t,_,rfl⟩ := hv
    rw [mul_assoc,idempotent]
  refine ⟨e,idempotent,?_⟩
  intro a
  let v := e*a*e
  have hv : v ∈ L := mul_mem (e*a) e he
  have ev : e*v = v := by simp only [v,← mul_assoc,idempotent]
  have preimage (t : M) (ht : t ∈ L) : ∃ q ∈ L, q*t=e := by
    have mem : e ∈ (fun q : M => q*t) '' L := (all t ht).symm ▸ he
    exact mem
  obtain ⟨q,hq,qv⟩ := preimage v hv
  let b := e*q
  have hb : b ∈ L := mul_mem e q hq
  have eb : e*b = b := by rw [show b=e*q from rfl,← mul_assoc,idempotent]
  have bv : b*v = e := by rw [show b=e*q from rfl,mul_assoc,qv,idempotent]
  obtain ⟨c,hc,cb⟩ := preimage b hb
  have cv : c=v := calc
    c = c*e := (right c hc).symm
    _ = c*(b*v) := by rw [bv]
    _ = (c*b)*v := (mul_assoc _ _ _).symm
    _ = v := by rw [cb,ev]
  have vb : v*b=e := cv ▸ cb
  refine ⟨b,eb,right b hb,?_,?_⟩
  · change b*(e*a*e)=e at bv
    simpa only [← mul_assoc,right b hb] using bv
  · change (e*a*e)*b=e at vb
    simpa only [mul_assoc,eb] using vb

end W868.CompactCorner

#print axioms W868.CompactCorner.exists_local_inverses
