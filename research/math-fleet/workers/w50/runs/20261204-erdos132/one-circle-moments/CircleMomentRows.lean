import CircleMomentIntrinsic

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def row (C : Finset Plane) (a : Plane) (d : ℝ) : ℕ :=
  (C.filter (fun x=>dist x a=d)).card

private theorem weighted (C : Finset Plane) (a : Plane) (D : Finset ℝ) (F : ℝ→ℝ)
    (covers : ∀x∈C,dist x a∈D) :
    (∑x∈C,F (dist x a)) = ∑d∈ D,(row C a d:ℝ)*F d := by
  classical
  calc
    _=∑x∈C,∑d∈D,if dist x a=d then F d else 0 := sum_congr rfl (fun x hx=>by
      simp [covers x hx])
    _=∑d∈D,∑x∈C,if dist x a=d then F d else 0 := sum_comm
    _=_ := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [row,nsmul_eq_mul]

/-- Outside the exceptional value the only unequal frequency is the
zero at a basepoint. Every observable therefore changes by F(e)−F(0). -/
theorem single_row_replacement (C : Finset Plane) {v a : Plane} (absent : v∉C) (base : a∈C)
    {e : ℝ} (ep : 0<e) (same : ∀d,d≠0→d≠e→row C v d=row C a d) (F : ℝ→ℝ) :
    (∑x∈C,F (dist x v))=(∑x∈C,F (dist x a))+F e-F 0 := by
  classical
  let G (d : ℝ) := if d=0 then 0 else F d-F e
  let D := (C.image (fun x=>dist x v))∪(C.image (fun x=>dist x a))
  have coverV (x : Plane) (hx : x∈C) : dist x v∈D := mem_union_left _ (mem_image_of_mem _ hx)
  have coverA (x : Plane) (hx : x∈C) : dist x a∈D := mem_union_right _ (mem_image_of_mem _ hx)
  have sameG : (∑x∈C,G (dist x v))=∑x∈C,G (dist x a) := by
    rw [weighted C v D G coverV,weighted C a D G coverA]
    apply sum_congr rfl
    intro d _
    by_cases zero : d=0
    · simp [G,zero]
    by_cases atE : d=e
    · simp [G,atE,ep.ne']
    · rw [same d zero atE]
  have out : (∑x∈C,F (dist x v))=(∑x∈C,G (dist x v))+(C.card:ℝ)*F e := by
    calc
      _=∑x∈C,(G (dist x v)+F e) := sum_congr rfl (fun x hx=>by
        have ne : x≠v := fun eq=>absent (eq ▸ hx)
        simp [G,dist_ne_zero.mpr ne])
      _=_ := by rw [sum_add_distrib]; simp [nsmul_eq_mul]
  have atBase : (∑x∈C,F (dist x a))=(∑x∈C,G (dist x a))+(C.card:ℝ)*F e+(F 0-F e) := by
    calc
      _=∑x∈C,(G (dist x a)+F e+(if x=a then F 0-F e else 0)) := by
        apply sum_congr rfl
        intro x _
        by_cases eq : x=a
        · simp [G,eq]
        · simp [G,eq,dist_ne_zero.mpr eq]
      _=_ := by simp [sum_add_distrib,nsmul_eq_mul,base]
  linarith only [out,atBase,sameG]

/-- The exceptional length is an actual v-spoke even when no basepoint
has a spoke of that length. -/
theorem exceptional_spoke (C : Finset Plane) {v a : Plane} (absent : v∉C) (base : a∈C)
    {e : ℝ} (ep : 0<e) (same : ∀d,d≠0→d≠e→row C v d=row C a d) :
    ∃x∈C,dist x v=e := by
  classical
  let F (d : ℝ) : ℝ := if d=e then 1 else 0
  have count := single_row_replacement C absent base ep same F
  by_contra! missing
  have zero : (∑x∈C,F (dist x v))=0 :=
    sum_eq_zero (fun x hx=>by simp [F,missing x hx])
  have nonneg : 0≤∑x∈C,F (dist x a) := sum_nonneg (fun x _=>by
    dsimp [F]; split <;> norm_num)
  have eF : F e=1 := by simp [F]
  have zF : F 0=0 := by simp [F,ne_of_lt ep]
  linarith only [count,zero,nonneg,eF,zF]

theorem no_single_row_exception (C : Finset Plane) (many : 5≤C.card) (v : Plane) (absent : v∉C)
    {e : ℝ} (ep : 0<e) (same : ∀a∈C,∀d,d≠0→d≠e→row C v d=row C a d) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<C.card)
  have four (a : Plane) : second C a=∑x∈C,(dist x a)^4 :=
    sum_congr rfl (fun x _=>by change ((dist x a)^2)^2=(dist x a)^4; ring)
  apply no_intrinsic_replacement C many v ep (exceptional_spoke C absent ha ep (same a ha))
  · intro x hx
    simpa only [first,sqDist,zero_pow (by decide : 2≠0),sub_zero] using
      (single_row_replacement C absent hx ep (same x hx) (fun t=>t^2))
  · intro x hx
    rw [four v,four x]
    simpa only [zero_pow (by decide : 4≠0),sub_zero] using
      (single_row_replacement C absent hx ep (same x hx) (fun t=>t^4))

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.single_row_replacement
#print axioms Erdos132.CircleRowMoments.exceptional_spoke
#print axioms Erdos132.CircleRowMoments.no_single_row_exception
