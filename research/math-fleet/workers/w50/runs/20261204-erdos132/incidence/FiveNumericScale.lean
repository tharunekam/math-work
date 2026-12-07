import FiveScaleFields
import Mathlib.Data.Fintype.Prod

namespace Erdos132.FiveNumericScale
open Erdos132.PlanarGram Erdos132.FivePositiveRatio Erdos132.FiniteScaleSeparation Finset
open scoped Classical

private def doubled (i j : Fin 5) : ℕ := 2*base i j+3*coefficient i j

private theorem no_collision : ∀ i j u v : Fin 5,
    doubled i j=doubled u v→FiveScaleFields.marked i j=FiveScaleFields.marked u v := by decide

/-- The field escape at five sites can mark ordinary numerical distances.
In the original realization the marked squares are 3/2, 3 and 6, while the
unmarked nonzero squares are 1, 2 and 4. -/
theorem ordinary_counterexample (K : Subfield ℝ) (s : ℝ) (out : s∉K) (hs : 0≤4*s-(s-1)^2) :
    ∃(A : Finset Plane) (M : Finset ℝ) (h : ℝ), A.card=5 ∧ 0<h ∧ h∉K ∧
      (∃e∈A.offDiag,dist e.1 e.2∉M) ∧ (∃e∈A.offDiag,dist e.1 e.2∈M) ∧
      (∀e∈A.offDiag,sqDist e.1 e.2∈K) ∧ Comparison A M h := by
  classical
  let r : ℝ := 3/2
  let h := s/r
  have rp : 0<r := by norm_num [r]
  have rr : 0≤4*r-(r-1)^2 := by norm_num [r]
  have sp : 0<s := by
    have nn : 0≤s := by nlinarith only [hs,sq_nonneg (s-1)]
    apply lt_of_le_of_ne nn
    rintro rfl
    norm_num at hs
  have rK : r∈K := K.div_mem (K.natCast_mem 3) (K.natCast_mem 2)
  have foreign : h∉K := by
    intro inside
    exact out (by simpa only [h,div_mul_cancel₀ s rp.ne'] using K.mul_mem inside rK)
  obtain ⟨p,ip,P⟩ := (FiveScaleInterval.realized_iff r).mpr rr
  obtain ⟨q,_,Q⟩ := (FiveScaleInterval.realized_iff s).mpr hs
  let A := (univ : Finset (Fin 5)).image p
  let M := ((univ : Finset (Fin 5×Fin 5)).filter (fun e => FiveScaleFields.marked e.1 e.2)).image
      (fun e => dist (p e.1) (p e.2))
  have pa (i : Fin 5) : p i∈A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have squares (i j : Fin 5) : (doubled i j:ℝ)=2*sqDist (p i) (p j) := by
    rw [P]
    dsimp only [doubled,r]
    push_cast
    ring
  have same (i j u v : Fin 5) (eq : dist (p i) (p j)=dist (p u) (p v)) :
      FiveScaleFields.marked i j=FiveScaleFields.marked u v := by
    apply no_collision
    have pair : (doubled i j:ℝ)=(doubled u v:ℝ) := by rw [squares,squares,sqDist,sqDist,eq]
    exact_mod_cast pair
  have marked (i j : Fin 5) : dist (p i) (p j)∈M ↔ FiveScaleFields.marked i j=true := by
    constructor
    · intro yes
      obtain ⟨e,he,eq⟩ := mem_image.mp yes
      exact (same e.1 e.2 i j eq).symm.trans (mem_filter.mp he).2
    · intro yes
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩
  have fixed : (p 0,p 1)∈A.offDiag := mem_offDiag.mpr ⟨pa 0,pa 1,ip.ne (by decide)⟩
  have varying : (p 0,p 3)∈A.offDiag := mem_offDiag.mpr ⟨pa 0,pa 3,ip.ne (by decide)⟩
  have size : A.card=5 := by rw [show A.card=(univ : Finset (Fin 5)).card from card_image_of_injective _ ip]; decide
  refine ⟨A,M,h,size,div_pos sp rp,foreign,⟨_,fixed,?_⟩,⟨_,varying,(marked 0 3).mpr
    FiveScaleFields.both.2⟩,?_,?_⟩
  · intro hit
    have tag := (marked 0 1).mp hit
    rw [FiveScaleFields.both.1] at tag
    contradiction
  · rintro ⟨a,b⟩ he
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [P]
    exact K.add_mem (K.natCast_mem _) (K.mul_mem rK (K.natCast_mem _))
  · let g := fun a : Plane => q (Function.invFun p a)
    have gp (i : Fin 5) : g (p i)=q i := congrArg q (Function.leftInverse_invFun ip i)
    refine ⟨g,?_⟩
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    change sqDist (g (p i)) (g (p j))=if dist (p i) (p j)∈M then _ else _
    rw [gp,gp,marked,Q,P]
    by_cases pos : 0<coefficient i j
    · have separate : ∀u v : Fin 5,0<coefficient u v→base u v=0 := by decide
      simp only [FiveScaleFields.marked,pos,decide_true,if_true,separate i j pos,Nat.cast_zero,zero_add,h]
      field_simp [rp.ne'] <;> ring
    · have c0 : coefficient i j=0 := by omega
      simp [FiveScaleFields.marked,c0]

end Erdos132.FiveNumericScale
#print axioms Erdos132.FiveNumericScale.ordinary_counterexample
