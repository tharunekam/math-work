import PhysicalConicGramCore
import PhysicalGramEliminants

namespace Erdos132.ConicGram
open Erdos132.ReflectedSparse
open Erdos132.PositiveGramPacket (hue variables)
open Erdos132.ReflectedPattern (digit)
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def linearValue (v : Linear) (u w : ℝ) : ℝ := v.a*u+v.b*w+v.c

noncomputable def quadValue (v : Quadratic) (u w : ℝ) : ℝ :=
  v.a*u^2+v.b*u*w+v.c*w^2+v.d*u+v.e*w+v.f

noncomputable def ratio (F : Family) (r : Nat → ℝ) (i : Nat) : ℝ :=
  (r (originalHue F 0))⁻¹*r (originalHue F i)

theorem eval_linear (X : Nat → ℝ) (L : Linear) (u w : Poly) :
    eval X (linPoly L u w)=linearValue L (eval X u) (eval X w) := by
  simp [linPoly,linearValue,eval_add,eval_mul,eval_constant]

theorem eval_quad (X : Nat → ℝ) (L : Quadratic) (u w : Poly) :
    eval X (quadPoly L u w)=quadValue L (eval X u) (eval X w) := by
  simp only [quadPoly,eval_add,eval_mul,eval_constant,eval_linear,quadValue,linearValue]
  ring

private theorem supported_zero (P : PositiveGramPacket.Packet) (t : Poly) (X : Nat → ℝ)
    (known : ∀ a∈P.goals,eval X a.2=0) (checked : supported P t=true) : eval X t=0 := by
  rcases Bool.or_eq_true_iff.mp checked with trivial|fromList
  · exact eval_zero X trivial
  · obtain ⟨a,member,matching⟩:=List.any_eq_true.mp fromList
    exact (equal_of_checked X matching).trans (known a member)

/-- The original unnormalized seven plane points force the entire displayed
two-variable affine palette and exact quadratic conic, after normalizing
by the squared edge of the measured equilateral base. -/
theorem original_family (F : Family) (P : PositiveGramPacket.Packet)
    (grade : PositiveGramPacket.valid P=true) (good : checked F P=true) (change : reindexed F P)
    (sites : Nat → Plane) (r : Nat → ℝ) (positive : ∀ i,i<5 → 0<r i)
    (distinct : ∀ i j,i<5 → j<5 → i≠j → r i≠r j)
    (edge : ∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 F.sourceWord i j)) :
    (∀ i,i<5 → F.scale*ratio F r i=linearValue (line F i) (ratio F r F.first) (ratio F r F.second)) ∧
      quadValue F.quad (ratio F r F.first) (ratio F r F.second)=0 := by
  obtain ⟨n,k,sBound,sInj,cBound,cInj,cross⟩:=change
  obtain ⟨left,quad⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨shape,lines⟩:=Bool.and_eq_true_iff.mp left
  have fields : P.n=7 ∧ P.k=5 ∧ 0<F.scale ∧ F.first<5 ∧ F.second<5 ∧ F.linear.length=5 := of_decide_eq_true shape
  let A:=fun i=>sites (originalSite F i)
  let R:=fun i=>r (originalHue F i)
  have cp (i : Nat) (hi : i<5) : originalHue F i<5:=cBound ⟨i,hi⟩
  have locPos (i : Nat) (hi : i<P.k) : 0<R i:=positive _ (cp i (k ▸ hi))
  have locDiff (i j : Nat) (hi : i<P.k) (hj : j<P.k) (ne : i≠j) : R i≠R j :=
    distinct _ _ (cp i (k ▸ hi)) (cp j (k ▸ hj))
      (cInj ⟨i,k ▸ hi⟩ ⟨j,k ▸ hj⟩ (fun e=>ne (congrArg Fin.val e)))
  have localEdges (i j : Nat) (hi : i<P.n) (hj : j<P.n) (ne : i≠j) :
      sqDist (A i) (A j)=R (digit P.n P.word i j%P.k) := by
    let a:Fin 7:=⟨i,n ▸ hi⟩
    let b:Fin 7:=⟨j,n ▸ hj⟩
    have neq : a≠b:=fun e=>ne (congrArg Fin.val e)
    have real:=edge _ _ (sBound a) (sBound b) (sInj a b neq)
    rw [cross a b neq] at real
    simpa only [A,R,n,k,a,b] using real
  let X:=variables (ratio F r)
  have all (a : Nat × Poly) (member : a∈P.goals) : eval X a.2=0 :=
    PositiveGramPacket.actual_palette_goal P grade (by omega) (by omega) (by omega)
      A R locPos locDiff localEdges a.1 a.2 member
  have unit : ratio F r 0=1 := inv_mul_cancel₀ (ne_of_gt (positive _ (cp 0 (by decide))))
  have value (c : Nat) (hc : c<5) : eval X (hue c)=ratio F r c :=
    PositiveGramPacket.eval_hue_of_lt_six _ unit _ (by omega)
  have first:=value F.first fields.2.2.2.1
  have second:=value F.second fields.2.2.2.2.1
  constructor
  · intro i hi
    have h:=supported_zero P (paletteGoal F i) X all (List.all_eq_true.mp lines i (List.mem_range.mpr hi))
    simp only [paletteGoal,eval_sub,eval_mul,eval_constant,eval_linear,value i hi,first,second] at h
    exact sub_eq_zero.mp h
  · have h:=supported_zero P (conicGoal F) X all quad
    simpa only [conicGoal,eval_quad,first,second] using h

end Erdos132.ConicGram
#print axioms Erdos132.ConicGram.original_family
