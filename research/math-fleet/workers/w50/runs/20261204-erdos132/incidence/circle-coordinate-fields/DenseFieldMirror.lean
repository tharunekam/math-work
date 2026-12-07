import ReflectionFiberCount
import ConstructibleTower

namespace Erdos132.DenseFieldMirror
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows
open scoped ComplexConjugate Classical

/-- Reflection in the perpendicular bisector of two distinct sites. -/
noncomputable def reflectPair (x y z:ℂ) : ℂ :=
  y-(y-x)/(conj y-conj x)*(conj z-conj x)
noncomputable def reflected (B:Finset ℂ) (x y:ℂ) :=
  B.filter (fun z => reflectPair x y z∈B ∧ reflectPair x y z≠z)

private theorem formula {K:IntermediateField ℚ ℂ} {u v:K} (un:u≠0) {x y:ℂ} (ne:x≠y)
    (sx:mirror u v x=y) (sy:mirror u v y=x) (z:ℂ) : mirror u v z=reflectPair x y z := by
  have uc : (u:ℂ)≠0 := fun h => un (Subtype.ext h)
  have cn : conj y-conj x≠0 := sub_ne_zero.mpr (fun h => ne.symm ((starRingEnd ℂ).injective h))
  have xx : conj x-(v:ℂ)=y*(u:ℂ) := (div_eq_iff uc).mp sx
  have yy : conj y-(v:ℂ)=x*(u:ℂ) := (div_eq_iff uc).mp sy
  have ratio : 1/(u:ℂ)= -(y-x)/(conj y-conj x) := by
    apply (div_eq_div_iff uc cn).mpr
    linear_combination yy-xx
  calc
    mirror u v z=y+(conj z-conj x)*(1/(u:ℂ)) := by
      dsimp only [mirror]
      field_simp [uc] <;> linear_combination xx
    _=reflectPair x y z := by rw [ratio]; unfold reflectPair; ring

private theorem spectrum_gain (K:IntermediateField ℚ ℂ) (A B:Finset ℂ) (p:ℂ)
    (sub:B⊆A) (pa:p∈A) (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) :
    (spectrum B).card+(fresh K B p).card≤(spectrum A).card := by
  classical
  have baseK (d:ℂ) (hd:d∈spectrum B) : d∈K := by
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨xb,yb,_⟩ := mem_offDiag.mp hm
    have eq : value x y=(x-y)*(conj x-conj y) := by
      rw [value,dist_eq_norm,Complex.sq_norm,←Complex.mul_conj,map_sub]
    rw [eq]
    exact K.mul_mem (K.sub_mem (bk _ xb) (bk _ yb)) (K.sub_mem (ck _ xb) (ck _ yb))
  have disj : Disjoint (spectrum B) (fresh K B p) := by
    apply disjoint_left.mpr
    intro d hd hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp hx).2 (baseK _ hd)
  rw [←card_union_of_disjoint disj]
  apply card_le_card
  intro d hd
  rcases mem_union.mp hd with old|newVal
  · obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp old
    obtain ⟨xb,yb,ne⟩ := mem_offDiag.mp hm
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub xb,sub yb,ne⟩,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp newVal
    obtain ⟨xb,notOld⟩ := mem_filter.mp hx
    have ne:p≠x := by
      rintro rfl
      exact notOld (by simpa [value] using K.zero_mem)
    exact mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨pa,sub xb,ne⟩,rfl⟩

/-- Every outside-quadratic observer either supplies a nearly
injective fresh row or lies on a specific heavily reflected base
bisector. Both spectra are the actual squared Euclidean labels. -/
theorem alternative (K:IntermediateField ℚ ℂ) (A B:Finset ℂ) (p:ℂ) (sub:B⊆A)
    (pa:p∈A) (no:OutsideQuadratics K p) (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) :
    (spectrum B).card+B.card≤(spectrum A).card+1 ∨
    ∃x∈B,∃y∈B,x≠y ∧ reflectPair x y p=p ∧
       (∀a b:ℂ,dist (reflectPair x y a) (reflectPair x y b)=dist a b) ∧
       2*(spectrum B).card+2*B.card≤2*(spectrum A).card+(reflected B x y).card := by
  classical
  have gain := spectrum_gain K A B p sub pa bk ck
  by_cases collision : ∃x∈B,∃y∈B,x≠y ∧ value p x=value p y
  · right
    obtain ⟨x,xb,y,yb,ne,hit⟩ := collision
    have out : p∉K := by
      intro pk
      apply no
      refine ⟨0,⟨-p^2,K.neg_mem (K.pow_mem pk 2)⟩,?_⟩
      change p^2+0*p+(-p^2)=0
      ring
    obtain ⟨u,v,un,_,fixed,isom,equiv⟩ := common_mirror K B p out bk ck xb yb ne hit
    have mirrorEq := formula un ne ((equiv x xb y yb ne).mp hit) ((equiv y yb x xb ne.symm).mp hit.symm)
    have newAll : B.filter (fun x => value p x∉K)=B := by
      ext z
      constructor
      · exact fun hz => (mem_filter.mp hz).1
      · intro zb
        exact mem_filter.mpr ⟨zb,fun dz => ne (old_injective K B p no bk ck zb dz xb yb hit)⟩
    have imgs : fresh K B p=B.image (value p) := by rw [fresh,newAll]
    have pEquiv : ∀a∈B,∀b∈B,a≠b → (value p a=value p b ↔ reflectPair x y a=b) := by
      intro a ab b bb different
      rw [←mirrorEq a]
      exact equiv a ab b bb different
    have count := ReflectionFiberCount.count B (value p) (reflectPair x y) pEquiv
    rw [←imgs] at count
    refine ⟨x,xb,y,yb,ne,(mirrorEq p).symm.trans fixed,?_,?_⟩
    · intro a b
      rw [←mirrorEq a,←mirrorEq b]
      exact isom a b
    · change _≤_+(B.filter (fun z => reflectPair x y z∈B ∧ reflectPair x y z≠z)).card
      omega
  · left
    let T := B.filter (fun x => value p x∉K)
    have inj : (↑T:Set ℂ).InjOn (value p) := by
      intro x hx y hy hit
      by_contra ne
      exact collision ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,ne,hit⟩
    have old := old_one K B p no bk ck
    have all : (B.filter (fun x => value p x∈K)).card+T.card=B.card := card_filter_add_card_filter_not (s:=B) _
    have images : (fresh K B p).card=T.card := card_image_of_injOn inj
    omega

end Erdos132.DenseFieldMirror
#print axioms Erdos132.DenseFieldMirror.alternative
