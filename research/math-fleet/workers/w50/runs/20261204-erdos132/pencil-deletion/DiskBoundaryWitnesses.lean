import DiskBoundaryOrder

namespace Erdos132.DiskBoundaryOrder
open Finset
open scoped Classical

private theorem power (x q o : Vec) :
    2*dot (q-o) (x-o)=sq (x-o)+sq (q-o)-sq (x-q) := by
  dsimp [sq,dot]
  ring

private theorem shifted_pos {q o : Vec} (different : q≠o) : 0<sq (q-o) := by
  by_contra! bad
  have hx : q.1=o.1 := by
    by_contra ne
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    dsimp [sq,dot] at bad
    nlinarith only [pos,bad,sq_nonneg (q.2-o.2)]
  have hy : q.2=o.2 := by
    by_contra ne
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    dsimp [sq,dot] at bad
    nlinarith only [pos,bad,sq_nonneg (q.1-o.1)]
  exact different (Prod.ext hx hy)

/-- The larger disk of a tight pair has at most two qualifying sites. -/
theorem charged_card (sites centres : Finset Vec) (r : Vec→ℝ) (o : Vec)
    (on : ∀x∈sites,sq (x-o)=(r o)^2)
    (inside : ∀x∈sites,∀q∈centres,sq (x-q)≤(r q)^2)
    (meet : ∀x∈sites,∃q∈centres,q≠o ∧ (r q)^2≤(r o)^2 ∧ sq (x-q)=(r q)^2) :
    sites.card≤2 := by
  classical
  by_cases ns : sites.Nonempty
  · obtain ⟨x₀,h₀⟩ := ns
    obtain ⟨q,hq,qo,qr,_⟩ := meet x₀ h₀
    let Z := sites.image (fun x=>x-o)
    have images : Z.card=sites.card := card_image_of_injOn (by
      intro x _ y _ eq
      have h := congrArg (fun z : Vec=>z+o) eq
      simpa only [sub_add_cancel] using h)
    rw [←images]
    apply tight_card Z (q-o) ((r o)^2) (shifted_pos qo)
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have id := power x q o
      rw [on x hx] at id
      linarith [inside x hx q hq,shifted_pos qo]
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact on x hx
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨a,ha,ao,small,eq⟩ := meet x hx
      let t := ((r o)^2+sq (a-o)-(r a)^2)/2
      refine ⟨a-o,t,?_,?_,?_⟩
      · dsimp [t]
        linarith [shifted_pos ao]
      · have id := power x a o
        rw [eq,on x hx] at id
        dsimp [t]
        linarith
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        have id := power v a o
        rw [on v hv] at id
        dsimp [t]
        linarith [inside v hv a ha]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ns]
    decide

/-- Among all feasible points on at least two different disk boundaries there
are at most two per centre. No restriction on multiple-boundary ties is needed. -/
theorem witnesses_card (sites centres : Finset Vec) (r : Vec→ℝ)
    (inside : ∀x∈sites,∀q∈centres,sq (x-q)≤(r q)^2)
    (twice : ∀x∈sites,∃a∈centres,∃b∈centres,a≠b ∧
      sq (x-a)=(r a)^2 ∧ sq (x-b)=(r b)^2) : sites.card≤2*centres.card := by
  classical
  let row (o : Vec) := sites.filter (fun x=>sq (x-o)=(r o)^2 ∧
    ∃q∈centres,q≠o ∧ (r q)^2≤(r o)^2 ∧ sq (x-q)=(r q)^2)
  have small (o : Vec) : (row o).card≤2 := by
    apply charged_card (row o) centres r o
    · intro x hx
      exact (mem_filter.mp hx).2.1
    · intro x hx
      exact inside x (mem_filter.mp hx).1
    · intro x hx
      exact (mem_filter.mp hx).2.2
  have cover : sites⊆centres.biUnion row := by
    intro x hx
    obtain ⟨a,ha,b,hb,ab,ea,eb⟩ := twice x hx
    rcases le_total ((r a)^2) ((r b)^2) with h|h
    · exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hx,eb,a,ha,ab,h,ea⟩⟩
    · exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,ea,b,hb,Ne.symm ab,h,eb⟩⟩
  calc
    _ ≤ (centres.biUnion row).card := card_le_card cover
    _ ≤ ∑o∈centres,(row o).card := card_biUnion_le
    _ ≤ ∑_o∈centres,2 := sum_le_sum (fun o _=>small o)
    _ = _ := by simp [Nat.mul_comm]

end Erdos132.DiskBoundaryOrder
#print axioms Erdos132.DiskBoundaryOrder.charged_card
#print axioms Erdos132.DiskBoundaryOrder.witnesses_card
