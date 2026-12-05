import RationalNormFrame
import QuadraticLatticeHeight

namespace Erdos132.RationalQuadraticHeight

open Finset
open Erdos132.DiameterArc (Plane)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A rare anchor suffices for reconstructing an integral frame. -/
theorem rare_anchor (A : Finset Plane) (h : 1<A.card) :
    ∃ a∈A, ∃ b∈A, dist a b∈rareDistances A := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨d,hd,_⟩ := CongruenceDiameter.exists_rare_of_collision A (fun _ => ())
    (fun _ => True) (by simp) ⟨u,hu,v,hv,ne,rfl⟩
  obtain ⟨⟨a,b⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hm
  change dist a b=d at heq
  exact ⟨a,ha,b,hb,heq.symm ▸ hd⟩

/-- The rational coordinates may have unbounded denominators. A common
rational normalization makes all realized squared norms integers. The height
bound is imposed directly on the resulting rare labels of the metric. -/
theorem eventually_many (c : ℕ) (hc : 0<c) (D m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
      ∀ (f : Plane → RationalNormFrame.Point) (t : ℚ) (label : ℝ → ℤ),
      (∀ x∈A, ∀ y∈A, (label (dist x y):ℚ)=t*RationalNormFrame.norm c (f x) (f y)) →
      (∀ d∈rareDistances A, 0<label d ∧ label d≤(A.card^D:ℕ)) →
      m≤(rareDistances A).card := by
  obtain ⟨K,applyK⟩ := QuadraticLatticeHeight.eventually_many c hc (2*D+1) m
  refine ⟨max (max K 2) (4*c),?_⟩
  intro A large f t label model height
  have ksmall : K≤A.card := ((le_max_left K 2).trans (le_max_left _ _)).trans large
  have two : 2≤A.card := ((le_max_right K 2).trans (le_max_left _ _)).trans large
  have coeff : 4*c≤A.card := (le_max_right _ _).trans large
  obtain ⟨a,ha,b,hb,hab⟩ := rare_anchor A (by omega)
  obtain ⟨site,frame⟩ := RationalNormFrame.integral_frame (A:Set Plane) a b ha hb c t f
    (fun x y => label (dist x y)) model
  let scale := 4*(c:ℤ)*label (dist a b)
  have positive : 0<scale := by
    have anchor := (height _ hab).1
    dsimp [scale]
    positivity
  apply applyK A ksmall site (fun d => scale*label d)
  · intro x hx y hy
    exact (frame x hx y hy).symm
  · intro d hd
    refine ⟨mul_pos positive (height d hd).1,?_⟩
    have factor : 4*(c:ℤ)≤(A.card:ℤ) := by exact_mod_cast coeff
    have bound₁ := mul_le_mul factor (height _ hab).2 (height _ hab).1.le (by positivity)
    have bound₂ := mul_le_mul bound₁ (height d hd).2 (height d hd).1.le
      (show (0:ℤ)≤(A.card:ℤ)*(A.card^D:ℕ) by positivity)
    change (4*(c:ℤ)*label (dist a b))*label d≤_
    convert bound₂ using 1 <;> push_cast <;> rw [pow_succ,show 2*D=D+D by omega,pow_add] <;> ring

end Erdos132.RationalQuadraticHeight

#print axioms Erdos132.RationalQuadraticHeight.rare_anchor
#print axioms Erdos132.RationalQuadraticHeight.eventually_many
