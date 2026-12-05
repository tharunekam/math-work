import SevenEdgeBridge
import ScaledMoments
import CenteredTriangleCode

namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

private def centeredShort (i j k : Fin 3) : Fin 21 → Bool :=
  ![true,true,true,true,true,true,false,false,
    decide (i≠0),decide (j≠0),decide (k≠0),false,
    decide (i≠1),decide (j≠1),decide (k≠1),
    decide (i≠2),decide (j≠2),decide (k≠2),false,false,false]

set_option maxRecDepth 4096 in
private theorem centered_short_count :
    ∀ i j k : Fin 3, (univ.filter (fun e : Fin 21 => centeredShort i j k e=true)).card=12 := by
  decide

set_option maxHeartbeats 1200000 in
/-- Six center spokes and two further short edges to each of the three
extensions give twelve distinct unordered pairs at the shortest length. -/
theorem centered_seven_short (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (h01 : sqDist (p 0) (p 1)=a) (h02 : sqDist (p 0) (p 2)=a) (h03 : sqDist (p 0) (p 3)=a)
    (h12 : sqDist (p 1) (p 2)=3*a) (h13 : sqDist (p 1) (p 3)=3*a)
    (h23 : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    12 ≤ pairMultiplicity A (Real.sqrt a) := by
  classical
  have get (i j : Fin 7) (ne : i≠j) : sqDist (p i) (p j)/a=1 ∨
      sqDist (p i) (p j)/a=3 ∨ sqDist (p i) (p j)/a=y := by
    rcases lengths i j ne with h|h|h
    · exact Or.inl (by rw [h,div_self ha.ne'])
    · exact Or.inr (Or.inl (by rw [h,mul_div_cancel_right₀ _ ha.ne']))
    · exact Or.inr (Or.inr (by rw [h,mul_comm a y,mul_div_cancel_right₀ _ ha.ne']))
  have unit {z w : Plane} (h : sqDist z w/a=1) : sqDist z w=a := by
    simpa only [one_mul] using (div_eq_iff ha.ne').mp h
  have classify (n : Fin 7) (h0 : 0≠n) (h1 : 1≠n) (h2 : 2≠n) (h3 : 3≠n) :
      ∃ i : Fin 3, sqDist (p 0) (p n)=a ∧ (i≠0 → sqDist (p 1) (p n)=a) ∧
        (i≠1 → sqDist (p 2) (p n)=a) ∧ (i≠2 → sqDist (p 3) (p n)=a) := by
    have hm := scaled_centered_triangle_moments (p 0) (p 1) (p 2) (p 3) (p n) ha
      h01 h02 h03 h12 h13 h23
    obtain ⟨hc,_,hh⟩ := centered_triangle_code y _ _ _ _ hy
      (get 0 n h0) (get 1 n h1) (get 2 n h2) (get 3 n h3) hm.1 hm.2
    rcases hh with ⟨x,z,_⟩|⟨x,_,w⟩|⟨_,z,w⟩
    · exact ⟨2,unit hc,fun _ => unit x,fun _ => unit z,fun bad => (bad rfl).elim⟩
    · exact ⟨1,unit hc,fun _ => unit x,fun bad => (bad rfl).elim,fun _ => unit w⟩
    · exact ⟨0,unit hc,fun bad => (bad rfl).elim,fun _ => unit z,fun _ => unit w⟩
  obtain ⟨i,c4,u4,v4,w4⟩ := classify 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨j,c5,u5,v5,w5⟩ := classify 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k,c6,u6,v6,w6⟩ := classify 6 (by decide) (by decide) (by decide) (by decide)
  have realdist {x z : Plane} (h : sqDist x z=a) : dist x z=Real.sqrt a := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt h
  rw [SevenBridge.pairMultiplicity_eq_edge_count A p hp hr,← centered_short_count i j k]
  apply card_le_card
  intro e he
  have h := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _,realdist ?_⟩
  fin_cases e <;> first
    | exact h01 | exact h02 | exact h03 | exact c4 | exact c5 | exact c6
    | exact u4 (of_decide_eq_true h) | exact u5 (of_decide_eq_true h) | exact u6 (of_decide_eq_true h)
    | exact v4 (of_decide_eq_true h) | exact v5 (of_decide_eq_true h) | exact v6 (of_decide_eq_true h)
    | exact w4 (of_decide_eq_true h) | exact w5 (of_decide_eq_true h) | exact w6 (of_decide_eq_true h)
    | exact (Bool.noConfusion h)

end Erdos132.Seven
#print axioms Erdos132.Seven.centered_seven_short
