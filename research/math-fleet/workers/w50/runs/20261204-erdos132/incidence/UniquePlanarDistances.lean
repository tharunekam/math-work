import OMAStatements.S_erdos_132
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod

namespace Erdos132.UniquePlanarDistances

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def upper (n : ℕ) : Finset (Fin n×Fin n) :=
  univ.filter fun e => e.1<e.2

theorem mem_upper {n : ℕ} {e : Fin n×Fin n} : e∈upper n ↔ e.1<e.2 := by
  simp [upper]

theorem upper_card (n : ℕ) : (upper n).card = n.choose 2 := by
  classical
  let U := upper n
  let V := U.image Prod.swap
  have disj : Disjoint U V := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hij rev
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp rev
    have e₁ : b=i := congrArg Prod.fst eq
    have e₂ : a=j := congrArg Prod.snd eq
    subst b
    subst a
    exact (mem_upper.mp hij).asymm (mem_upper.mp hab)
  have both : (univ : Finset (Fin n)).offDiag=U∪V := by
    ext e
    obtain ⟨i,j⟩ := e
    constructor
    · intro h
      rcases lt_or_gt_of_ne (mem_offDiag.mp h).2.2 with less|more
      · exact mem_union_left _ (mem_upper.mpr less)
      · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_upper.mpr more,rfl⟩)
    · intro h
      refine mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩
      rcases mem_union.mp h with h|h
      · exact (mem_upper.mp h).ne
      · obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
        have e₁ : b=i := congrArg Prod.fst eq
        have e₂ : a=j := congrArg Prod.snd eq
        subst b
        subst a
        exact (mem_upper.mp hab).ne'
  have count : (univ : Finset (Fin n)).offDiag.card=n*(n-1) := by
    simp only [offDiag_card,card_univ,Fintype.card_fin,Nat.mul_sub,Nat.mul_one]
  have vc : V.card=U.card := card_image_of_injective _ Prod.swap_injective
  rw [both,card_union_of_disjoint disj,vc] at count
  change (upper n).card+(upper n).card=n*(n-1) at count
  rw [Nat.choose_two_right]
  omega

noncomputable def sites {n : ℕ} (g : Fin n→Plane) : Finset Plane := univ.image g
noncomputable def edgeLength {n : ℕ} (g : Fin n→Plane) (e : Fin n×Fin n) : ℝ := dist (g e.1) (g e.2)
noncomputable def spectrum (S : Finset Plane) : Finset ℝ := S.offDiag.image fun e => dist e.1 e.2

private theorem site_mem {n : ℕ} (g : Fin n→Plane) (i : Fin n) : g i∈sites g :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem spectrum_upper {n : ℕ} (g : Fin n→Plane) (inj : Function.Injective g) :
    spectrum (sites g)=(upper n).image (edgeLength g) := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp h
    obtain ⟨hx,hy,diff⟩ := mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rcases lt_or_gt_of_ne (fun h => diff (congrArg g h)) with less|more
    · exact mem_image.mpr ⟨(i,j),mem_upper.mpr less,eq⟩
    · exact mem_image.mpr ⟨(j,i),mem_upper.mpr more,(dist_comm _ _).trans eq⟩
  · intro h
    obtain ⟨⟨i,j⟩,lt,eq⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(g i,g j),mem_offDiag.mpr
      ⟨site_mem g i,site_mem g j,fun h => (mem_upper.mp lt).ne (inj h)⟩,eq⟩

private theorem ordered_fiber {n : ℕ} (g : Fin n→Plane)
    (unique : Set.InjOn (edgeLength g) (↑(upper n) : Set (Fin n×Fin n)))
    {i j a b : Fin n} (ij : i<j) (ab : a≠b) (eq : dist (g a) (g b)=dist (g i) (g j)) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
  rcases lt_or_gt_of_ne ab with less|more
  · have e : (a,b)=(i,j) := unique (mem_upper.mpr less) (mem_upper.mpr ij) eq
    exact Or.inl (Prod.mk.inj e)
  · have e : (b,a)=(i,j) := unique (mem_upper.mpr more) (mem_upper.mpr ij) ((dist_comm _ _).trans eq)
    exact Or.inr ⟨(Prod.mk.inj e).2,(Prod.mk.inj e).1⟩

theorem multiplicity_one {n : ℕ} (g : Fin n→Plane) (inj : Function.Injective g)
    (unique : Set.InjOn (edgeLength g) (↑(upper n) : Set (Fin n×Fin n)))
    {i j : Fin n} (ij : i<j) : pairMultiplicity (sites g) (dist (g i) (g j))=1 := by
  classical
  let F := (sites g).offDiag.filter fun e => dist e.1 e.2=dist (g i) (g j)
  have diff : g i≠g j := fun h => ij.ne (inj h)
  have one : (g i,g j)∈F := mem_filter.mpr ⟨mem_offDiag.mpr ⟨site_mem g i,site_mem g j,diff⟩,rfl⟩
  have two : (g j,g i)∈F := mem_filter.mpr ⟨mem_offDiag.mpr ⟨site_mem g j,site_mem g i,diff.symm⟩,dist_comm _ _⟩
  have exactly : F={(g i,g j),(g j,g i)} := by
    apply Finset.Subset.antisymm
    · rintro ⟨x,y⟩ h
      obtain ⟨off,eq⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      rcases ordered_fiber g unique ij (fun h => ne (congrArg g h)) eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · exact insert_subset one (singleton_subset_iff.mpr two)
  have ne : (g i,g j)≠(g j,g i) := fun eq => diff (congrArg Prod.fst eq)
  change F.card/2=1
  rw [exactly]
  simp [ne]

theorem all_rare {n : ℕ} (g : Fin n→Plane) (inj : Function.Injective g)
    (unique : Set.InjOn (edgeLength g) (↑(upper n) : Set (Fin n×Fin n))) :
    rareDistances (sites g)=spectrum (sites g) := by
  classical
  apply Finset.filter_eq_self.mpr
  intro d h
  change d∈spectrum (sites g) at h
  rw [spectrum_upper g inj] at h
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp h
  change 1≤pairMultiplicity (sites g) (dist (g i) (g j)) ∧ pairMultiplicity (sites g) (dist (g i) (g j))≤(sites g).card
  rw [multiplicity_one g inj unique (mem_upper.mp ij)]
  exact ⟨Nat.le_refl _,card_pos.mpr ⟨g i,site_mem g i⟩⟩

theorem maximal {n : ℕ} (g : Fin n→Plane) (inj : Function.Injective g)
    (unique : Set.InjOn (edgeLength g) (↑(upper n) : Set (Fin n×Fin n))) :
    (rareDistances (sites g)).card=n.choose 2 := by
  rw [all_rare g inj unique,spectrum_upper g inj,card_image_of_injOn unique,upper_card]

end Erdos132.UniquePlanarDistances
#print axioms Erdos132.UniquePlanarDistances.upper_card
#print axioms Erdos132.UniquePlanarDistances.spectrum_upper
#print axioms Erdos132.UniquePlanarDistances.multiplicity_one
#print axioms Erdos132.UniquePlanarDistances.all_rare
#print axioms Erdos132.UniquePlanarDistances.maximal
