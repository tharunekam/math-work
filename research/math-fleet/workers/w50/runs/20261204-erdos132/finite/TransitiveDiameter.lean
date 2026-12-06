import DiameterMatchingCrossings

namespace Erdos132.TransitiveDiameter

open Finset Erdos132.ScarceColourCover (Plane)
open Erdos132.DiameterMatchingCrossings (side separate)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical BigOperators

private theorem cycle (a b c : Plane) : side b c a = side a b c := by unfold side; ring

/-- The three oriented areas against an arbitrary fourth point sum to the
area of the original triangle, whether or not that point is inside it. -/
private theorem sum_sides (a b c p : Plane) :
    side a b p + side b c p + side c a p = side a b c := by unfold side; ring

/-- A fourth point cannot be a diameter neighbour of all three vertices
of a diameter triangle. The three opposite-edge crossings and the signed
area identity prove this without an affine-independence assumption. -/
theorem no_four {A : Finset Plane} {D : ℝ} {a b c p : Plane}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hp : p∈A)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (pa : p≠a) (pb : p≠b) (pc : p≠c)
    (dab : dist a b=D) (dac : dist a c=D) (dbc : dist b c=D)
    (dap : dist a p=D) (dbp : dist b p=D) (dcp : dist c p=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y ≤ D) : False := by
  have h₁ := separate ha hb hc hp dab dcp ac.symm bc.symm pa pb upper
  have h₂ := separate hb hc ha hp dbc dap ab ac pb pc upper
  have dca : dist c a = D := (dist_comm c a).trans dac
  have h₃ := separate hc ha hb hp dca dbp bc ab.symm pc pa upper
  rw [cycle a b c] at h₂
  rw [cycle b c a, cycle a b c] at h₃
  have sum := congrArg (fun t : ℝ => side a b c * t) (sum_sides a b c p)
  nlinarith only [sum,h₁,h₂,h₃,sq_nonneg (side a b c)]

/-- Any edge of diameter length has an endpoint on a given diameter triangle. -/
theorem meets_triangle {A : Finset Plane} {D : ℝ} {a b c p q : Plane}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hp : p∈A) (hq : q∈A)
    (pa : a≠p) (pb : b≠p) (pc : c≠p) (qa : a≠q) (qb : b≠q) (qc : c≠q)
    (dab : dist a b=D) (dac : dist a c=D) (dbc : dist b c=D) (dpq : dist p q=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y ≤ D) : False := by
  have h₁ := separate hp hq ha hb dpq dab pa qa pb qb upper
  have h₂ := separate hp hq hb hc dpq dbc pb qb pc qc upper
  have h₃ := separate hp hq ha hc dpq dac pa qa pc qc upper
  rcases mul_neg_iff.mp h₁ with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases mul_neg_iff.mp h₂ with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases mul_neg_iff.mp h₃ with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

noncomputable def edges (A : Finset Plane) (D : ℝ) := A.offDiag.filter (fun e => dist e.1 e.2=D)

/-- If diameter edges are exactly the distinct pairs in the same class of a
partition, they form a matching, or comprise exactly one triangle. -/
theorem matching_or_triangle {ι : Type*} (A : Finset Plane) (D : ℝ) (tag : Plane → ι)
    (rule : ∀ x∈A, ∀ y∈A, x≠y → (dist x y=D ↔ tag x=tag y))
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) :
    (∀ x∈A, ((edges A D).filter (fun e => e.1=x)).card ≤ 1) ∨
    ∃ T ⊆ A, T.card=3 ∧ edges A D=T.offDiag := by
  classical
  by_cases m : ∀ x∈A, ((edges A D).filter (fun e => e.1=x)).card ≤ 1
  · exact Or.inl m
  right
  push_neg at m
  obtain ⟨a,ha,m⟩ := m
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp m
  obtain ⟨eu,ua⟩ := mem_filter.mp hu
  obtain ⟨ev,va⟩ := mem_filter.mp hv
  obtain ⟨ou,du⟩ := mem_filter.mp eu
  obtain ⟨ov,dv⟩ := mem_filter.mp ev
  obtain ⟨_,hb,ab⟩ := mem_offDiag.mp ou
  obtain ⟨_,hc,ac⟩ := mem_offDiag.mp ov
  rw [ua] at du ab
  rw [va] at dv ac
  let b := u.2
  let c := v.2
  have bc : b≠c := fun h => uv (Prod.ext (ua.trans va.symm) h)
  have gb := (rule a ha b hb ab).mp du
  have gc := (rule a ha c hc ac).mp dv
  have dbc := (rule b hb c hc bc).mpr (gb.symm.trans gc)
  let T : Finset Plane := {a,b,c}
  have subset : T ⊆ A := by simp [T,ha,hb,hc]
  have in_class {p : Plane} (pT : p∈T) : tag p=tag a := by
    rcases (show p=a ∨ p=b ∨ p=c by simpa [T] using pT) with rfl|rfl|rfl
    · rfl
    · exact gb.symm
    · exact gc.symm
  have outside {p : Plane} (hp : p∈A) (pn : p∉T) : tag p ≠ tag a := by
    intro g
    have h : p≠a ∧ p≠b ∧ p≠c := by simpa [T,not_or] using pn
    exact no_four ha hb hc hp ab ac bc h.1 h.2.1 h.2.2 du dv dbc
      ((rule a ha p hp h.1.symm).mpr g.symm)
      ((rule b hb p hp h.2.1.symm).mpr (gb.symm.trans g.symm))
      ((rule c hc p hp h.2.2.symm).mpr (gc.symm.trans g.symm)) upper
  refine ⟨T,subset,by simp [T,ab,ac,bc],?_⟩
  ext ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨ho,hd⟩ := mem_filter.mp h
    obtain ⟨hp,hq,pq⟩ := mem_offDiag.mp ho
    have g := (rule p hp q hq pq).mp hd
    by_cases pt : p∈T
    · have qt : q∈T := by by_contra n; exact outside hq n (g.symm.trans (in_class pt))
      exact mem_offDiag.mpr ⟨pt,qt,pq⟩
    · have qt : q∉T := fun qt => outside hp pt (g.trans (in_class qt))
      have hn : p≠a ∧ p≠b ∧ p≠c := by simpa [T,not_or] using pt
      have kn : q≠a ∧ q≠b ∧ q≠c := by simpa [T,not_or] using qt
      exact (meets_triangle ha hb hc hp hq hn.1.symm hn.2.1.symm hn.2.2.symm
        kn.1.symm kn.2.1.symm kn.2.2.symm du dv dbc hd upper).elim
  · intro h
    obtain ⟨pt,qt,pq⟩ := mem_offDiag.mp h
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨subset pt,subset qt,pq⟩,
      (rule p (subset pt) q (subset qt) pq).mpr ((in_class pt).trans (in_class qt).symm)⟩

/-- On at least six sites, a diameter graph with partition classes has at most
half as many edges as sites. A single whole triangle contributes three edges. -/
theorem half {ι : Type*} (A : Finset Plane) (D : ℝ) (tag : Plane → ι)
    (size : 6 ≤ A.card)
    (rule : ∀ x∈A, ∀ y∈A, x≠y → (dist x y=D ↔ tag x=tag y))
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) : pairMultiplicity A D ≤ A.card/2 := by
  classical
  rcases matching_or_triangle A D tag rule upper with matchBound | ⟨T,_,three,tri⟩
  · have h : (edges A D).card ≤ A.card := calc
      _ = ∑ a∈A, ((edges A D).filter fun e => e.1=a).card :=
        card_eq_sum_card_fiberwise (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
      _ ≤ ∑ _a∈A, 1 := sum_le_sum matchBound
      _ = A.card := by simp
    exact Nat.div_le_div_right h
  · change (edges A D).card / 2 ≤ A.card / 2
    rw [tri,offDiag_card,three]
    omega

end Erdos132.TransitiveDiameter

#print axioms Erdos132.TransitiveDiameter.no_four
#print axioms Erdos132.TransitiveDiameter.meets_triangle
#print axioms Erdos132.TransitiveDiameter.matching_or_triangle
#print axioms Erdos132.TransitiveDiameter.half
