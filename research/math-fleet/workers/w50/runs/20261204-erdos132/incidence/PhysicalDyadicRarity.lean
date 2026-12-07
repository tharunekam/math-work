import DyadicTenClassification
import ReflectionTenCanonical
import FiniteForeignPalette
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.PhysicalDyadicRarity
open Finset Erdos132.PlanarGram Erdos132.TenLocalMarkedSupport OMA.S_erdos_132
open scoped Classical

/-- The classified graph uses ordinary Euclidean lengths as labels. Choosing
any enumeration of the physical ten-site subset gives the literal graph in
the finite certificate. The support is then transported back to actual sites. -/
theorem ten (T : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) (x h : ℝ)
    (size : T.card=10) (nx : x≠0) (positive : 0<h) (nontrivial : h≠1)
    (powers : ∀d∈M,∃k : ℕ,d^2=x*4^k)
    (rule : ∀e∈T.offDiag,sqDist (f e.1) (f e.2)=if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    StarOrFour (ReflectionTenCanonical.graph T M) := by
  classical
  let e : T ≃ Fin 10 := Fintype.equivFinOfCardEq (by simpa using size)
  let X (i : Fin 10) := (e.symm i).val
  let E (i j : Fin 10) := decide (i≠j ∧ dist (X i) (X j)∈M)
  have inj : Function.Injective X := Subtype.val_injective.comp e.symm.injective
  have sym (i j : Fin 10) : E i j=E j i := by simp only [E,ne_comm i j,dist_comm (X i) (X j)]
  have ir (i : Fin 10) : E i i=false := by simp [E]
  let ex (i j : Fin 10) := if test : dist (X i) (X j)∈M then Classical.choose (powers _ test) else 0
  have level (i j : Fin 10) (hit : E i j=true) : sqDist (X i) (X j)=x*4^ex i j := by
    have data : i≠j ∧ dist (X i) (X j)∈M := of_decide_eq_true hit
    simpa [sqDist,ex,data.2] using Classical.choose_spec (powers _ data.2)
  have compare (i j : Fin 10) : sqDist (f (X i)) (f (X j))=
      if E i j then h*sqDist (X i) (X j) else sqDist (X i) (X j) := by
    by_cases eq : i=j
    · subst j
      simp [sqDist,ir]
    · have pair : (X i,X j)∈T.offDiag := mem_offDiag.mpr ⟨(e.symm i).property,(e.symm j).property,inj.ne eq⟩
      simpa [E,eq] using rule _ pair
  have classed := DyadicTenClassification.physical X (fun i => f (X i)) E ex inj sym ir nx positive nontrivial level compare
  have into {z : Finset Plane} (zmem : z∈ReflectionTenCanonical.graph T M) :
      ∃i j : Fin 10,E i j=true ∧ z={X i,X j} := by
    obtain ⟨⟨u,v⟩,mem,eq⟩ := mem_image.mp zmem
    obtain ⟨off,distM⟩ := mem_filter.mp mem
    obtain ⟨ut,vt,uv⟩ := mem_offDiag.mp off
    let i := e ⟨u,ut⟩
    let j := e ⟨v,vt⟩
    have ui : X i=u := by simp [X,i]
    have vj : X j=v := by simp [X,j]
    have ne : i≠j := fun same => uv (ui.symm.trans ((congrArg X same).trans vj))
    exact ⟨i,j,by simpa [E,ui,vj,ne] using distM,by simpa [ui,vj] using eq.symm⟩
  rcases classed with ⟨c,all⟩|⟨S,small,all⟩
  · left
    refine ⟨X c,?_⟩
    intro z hz
    obtain ⟨i,j,yes,rfl⟩ := into hz
    rcases all i j yes with rfl|rfl <;> simp
  · right
    refine ⟨S.image X,card_image_le.trans small,?_⟩
    intro z hz v hv
    obtain ⟨i,j,yes,rfl⟩ := into hz
    obtain ⟨si,sj⟩ := all i j yes
    rcases mem_insert.mp hv with hi|hj
    · exact mem_image.mpr ⟨i,si,hi.symm⟩
    · exact mem_image.mpr ⟨j,sj,(mem_singleton.mp hj).symm⟩

/-- Canonical linear actual rarity for a class of squared lengths admitting
a second physical realization with a single nonidentity positive multiplier. -/
theorem compared (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) (x h : ℝ)
    (size : 10≤A.card) (nx : x≠0) (positive : 0<h) (nontrivial : h≠1)
    (nonempty : M.Nonempty) (realized : ∀d∈M,∃e∈A.offDiag,dist e.1 e.2=d)
    (powers : ∀d∈M,∃k : ℕ,d^2=x*4^k)
    (rule : ∀e∈A.offDiag,sqDist (f e.1) (f e.2)=if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  apply ReflectionTenCanonical.quarter A f M h size positive nontrivial nonempty realized rule
  intro T subset card
  apply ten T f M x h card nx positive nontrivial powers
  intro e mem
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp mem
  exact rule e (mem_offDiag.mpr ⟨subset ha,subset hb,ne⟩)

/-- Intrinsic version. All unmarked squared distances must lie in K and the
positive dyadic seed x must be outside K. There is no second placement,
field embedding, or enumeration among the hypotheses. -/
theorem foreign (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 10≤A.card) (xp : 0<x) (outside : x∉K) (nonempty : M.Nonempty)
    (realized : ∀d∈M,∃e∈A.offDiag,dist e.1 e.2=d) (powers : ∀d∈M,∃k : ℕ,d^2=x*4^k)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M)
    (ordinary : ∀e∈A.offDiag,dist e.1 e.2∉M→sqDist e.1 e.2∈K) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  have zero : (0:ℝ)∉M := by
    intro no
    obtain ⟨k,eq⟩ := powers 0 no
    have pos : 0<x*(4:ℝ)^k := mul_pos xp (by positivity)
    rw [←eq] at pos
    norm_num at pos
  have varies : ∃e∈A.offDiag,dist e.1 e.2∈M := by
    obtain ⟨d,hd⟩ := nonempty
    obtain ⟨e,he,eq⟩ := realized d hd
    exact ⟨e,he,eq.symm ▸ hd⟩
  have special (e : Plane × Plane) (_ : e∈A.offDiag) (yes : dist e.1 e.2∈M) : sqDist e.1 e.2/x∈K := by
    obtain ⟨k,eq⟩ := powers _ yes
    have member : (4:ℝ)^k∈K := K.pow_mem (K.natCast_mem 4) k
    change (dist e.1 e.2)^2/x∈K
    rw [eq]
    have cancel : x*4^k/x=(4:ℝ)^k := by field_simp [xp.ne']
    rwa [cancel]
  obtain ⟨h,hp,ne,f,rule⟩ := FiniteForeignPalette.measured A M K x (by omega) xp outside zero fixed varies ordinary special
  exact compared A f M x h size xp.ne' hp ne nonempty realized powers rule

end Erdos132.PhysicalDyadicRarity
#print axioms Erdos132.PhysicalDyadicRarity.ten
#print axioms Erdos132.PhysicalDyadicRarity.compared
#print axioms Erdos132.PhysicalDyadicRarity.foreign
