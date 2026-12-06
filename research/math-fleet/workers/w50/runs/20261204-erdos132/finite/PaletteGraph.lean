import ScarceColourCover
import RareGraphTuran

namespace Erdos132.PaletteGraph

open Finset SimpleGraph
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def graph (A : Finset Plane) (T : Finset ℝ) : SimpleGraph A where
  Adj x y := x ≠ y ∧ Dist.dist (x : Plane) (y : Plane) ∈ T
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, (dist_comm (x : Plane) y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem directed_length_count (A : Finset Plane) (d : ℝ) :
    (A.offDiag.filter (fun p : Plane × Plane => Dist.dist p.1 p.2 = d)).card = 2*pairMultiplicity A d := by
  classical
  obtain ⟨F,size,dis,eq⟩ := Erdos132.ScarceColourCover.orient A d
  rw [← eq,card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,size,two_mul]

theorem count (A : Finset Plane) (T : Finset ℝ) :
    (graph A T).edgeFinset.card = ∑ d ∈ T, pairMultiplicity A d := by
  classical
  let forget : A × A → Plane × Plane := fun p => (p.1.val,p.2.val)
  have inj : Function.Injective forget := by
    intro p q eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  let arcs := (univ : Finset (A × A)).filter (fun p => (graph A T).Adj p.1 p.2)
  have physical : arcs.image forget = A.offDiag.filter (fun p : Plane × Plane => Dist.dist p.1 p.2 ∈ T) := by
    ext ⟨x,y⟩
    constructor
    · intro mem
      obtain ⟨⟨u,v⟩,h,imageEq⟩ := mem_image.mp mem
      have left : (u:Plane)=x := congrArg Prod.fst imageEq
      have right : (v:Plane)=y := congrArg Prod.snd imageEq
      subst x
      subst y
      have adj : u≠v ∧ Dist.dist (u:Plane) v ∈ T := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨u.property,v.property,fun eq => adj.1 (Subtype.ext eq)⟩,adj.2⟩
    · intro mem
      obtain ⟨edge,col⟩ := mem_filter.mp mem
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
      refine mem_image.mpr ⟨(⟨x,hx⟩,⟨y,hy⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      exact ⟨fun eq => ne (congrArg Subtype.val eq),col⟩
  have doubled : 2*(graph A T).edgeFinset.card = 2*(∑ d ∈ T,pairMultiplicity A d) := by
    calc
      _ = arcs.card := (graph A T).two_mul_card_edgeFinset
      _ = (arcs.image forget).card := (card_image_of_injective _ inj).symm
      _ = _ := by
        rw [physical,← sum_card_fiberwise_eq_card_filter A.offDiag T (fun p : Plane × Plane => Dist.dist p.1 p.2)]
        simp_rw [directed_length_count,Finset.mul_sum]
  omega

theorem core_from_clique {A : Finset Plane} {T : Finset ℝ} {n : Nat} {K : Finset A}
    (h : (graph A T)ᶜ.IsNClique n K) :
    ∃ B ⊆ A, B.card=n ∧ Disjoint (spectrum B) T := by
  classical
  let B := K.image (fun x : A => (x : Plane))
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact v.property
  refine ⟨B,sub,(card_image_of_injective _ Subtype.val_injective).trans h.card_eq,?_⟩
  apply Finset.disjoint_left.mpr
  intro d hd ht
  obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have diff : u≠v := fun eq => ne (congrArg Subtype.val eq)
  have avoided := ((graph A T).compl_adj u v).mp (h.isClique hu hv diff)
  exact avoided.2 ⟨diff,ht⟩

/-- Any collection of distance classes of total multiplicity at most m+2 vanishes
on m+1 original sites unless its graph is the complement of the balanced Turán graph. -/
theorem odd_palette_boundary {A : Finset Plane} (T : Finset ℝ) {m : ℕ} (hm : 1 ≤ m)
    (sites : A.card=2*m+1) (mass : (∑ d ∈ T,pairMultiplicity A d) ≤ m+2) :
    (∃ B ⊆ A, B.card=m+1 ∧ Disjoint (spectrum B) T) ∨
    ((∑ d ∈ T,pairMultiplicity A d)=m+2 ∧ Nonempty ((graph A T)ᶜ ≃g turanGraph (2*m+1) m)) := by
  classical
  have size : Fintype.card A=2*m+1 := (Fintype.card_coe A).trans sites
  have sameEdges : (graph A T)ᶜᶜ.edgeFinset = (graph A T).edgeFinset :=
    SimpleGraph.edgeFinset_inj.mpr (compl_compl _)
  have budget : (graph A T)ᶜᶜ.edgeFinset.card ≤ m+2 := by
    rw [sameEdges,count]
    exact mass
  rcases Erdos132.RareGraphTuran.odd_boundary (graph A T)ᶜ hm size budget with ⟨K,hK⟩|⟨full,iso⟩
  · exact Or.inl (core_from_clique hK)
  · rw [sameEdges,count] at full
    exact Or.inr ⟨full,iso⟩

end Erdos132.PaletteGraph
#print axioms Erdos132.PaletteGraph.directed_length_count
#print axioms Erdos132.PaletteGraph.count
#print axioms Erdos132.PaletteGraph.core_from_clique
#print axioms Erdos132.PaletteGraph.odd_palette_boundary
