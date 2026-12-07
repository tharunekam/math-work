import NinePhysicalDeletion

namespace Erdos132.NineMatchingDegrees
open Finset Erdos132.PlanarGram Erdos132.RareEdgeDeletion Erdos132.NinePhysicalDeletion
open Erdos132.DoubleMatchingSelection (endpoint)
open scoped Classical

private theorem witness {A : Finset Plane} {d : ℝ} {F : Edges} (f : Orientation A d F)
    {x y : Plane} (hx : x∈A) (hy : y∈A) (ne : x≠y) (eq : dist x y=d) :
    ∃e∈F,endpoint x e ∧ endpoint y e := by
  rcases f.cover hx hy ne eq with a|a
  · exact ⟨(x,y),a,Or.inl rfl,Or.inr rfl⟩
  · exact ⟨(y,x),a,Or.inr rfl,Or.inl rfl⟩

private theorem common {F : Edges} (matching : ¬Adjacent F)
    {a b : Plane×Plane} (ha : a∈F) (hb : b∈F) {x : Plane}
    (hx : endpoint x a) (hy : endpoint x b) : a=b := by
  by_contra ne
  exact matching ⟨a,ha,b,hb,ne,x,hx,hy⟩

/-- Every site has at most one neighbour at a matching distance. -/
theorem unique_neighbour {A : Finset Plane} {d : ℝ} {F : Edges} (f : Orientation A d F)
    (matching : ¬Adjacent F) {x y z : Plane} (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (first : dist x y=d) (second : dist x z=d) : y=z := by
  obtain ⟨a,ha,xa,ya⟩ := witness f hx hy xy first
  obtain ⟨b,hb,xb,zb⟩ := witness f hx hz xz second
  have same := common matching ha hb xa xb
  subst b
  rcases xa with x1|x2 <;> rcases ya with y1|y2 <;> rcases zb with z1|z2 <;> grind

/-- If a three-edge matching crosses a three-site deleted set, all three
exterior vertices have a unique partner in the remaining sites. -/
theorem crossing_partners {A D : Finset Plane} {d : ℝ} {F : Edges} (f : Orientation A d F)
    (matching : ¬Adjacent F) (count : F.card=D.card) (sub : D⊆A)
    (cross : ∀e∈F,(e.1∈D ∧ e.2∈A\D) ∨ (e.2∈D ∧ e.1∈A\D)) :
    ∀x∈D, ∃! y : Plane,y∈A\D ∧ dist x y=d := by
  classical
  let out (e : Plane×Plane) := if e.1∈D then e.1 else e.2
  let partner (e : Plane×Plane) := if e.1∈D then e.2 else e.1
  have sides (e : Plane×Plane) (mem : e∈F) :
      out e∈D ∧ partner e∈A\D ∧ endpoint (out e) e ∧ dist (out e) (partner e)=d := by
    rcases cross e mem with ⟨first,second⟩|⟨second,first⟩
    · simpa [out,partner,first,endpoint] using And.intro first (And.intro second (f.edge mem).2.2.2)
    · have no := (mem_sdiff.mp first).2
      simpa [out,partner,no,endpoint,dist_comm e.2 e.1] using And.intro second (And.intro first (f.edge mem).2.2.2)
  have inj : Set.InjOn out (F : Set (Plane×Plane)) := by
    intro e he g hg eq
    apply common matching he hg (sides e he).2.2.1
    exact eq.symm ▸ (sides g hg).2.2.1
  have covered : F.image out=D := by
    apply eq_of_subset_of_card_le
    · intro x mem
      obtain ⟨e,he,rfl⟩ := mem_image.mp mem
      exact (sides e he).1
    · rw [card_image_of_injOn inj,count]
  intro x hx
  obtain ⟨e,he,eq⟩ := mem_image.mp (covered.symm ▸ hx)
  have spec := sides e he
  have existsOne : dist x (partner e)=d := eq ▸ spec.2.2.2
  refine ⟨partner e,⟨spec.2.1,existsOne⟩,?_⟩
  intro y hy
  have first : x≠y := fun same => (mem_sdiff.mp hy.1).2 (same ▸ hx)
  have last : x≠partner e := fun same => (mem_sdiff.mp spec.2.1).2 (same ▸ hx)
  exact unique_neighbour f matching (sub hx) (mem_sdiff.mp hy.1).1 (mem_sdiff.mp spec.2.1).1
    first last hy.2 existsOne

end Erdos132.NineMatchingDegrees
#print axioms Erdos132.NineMatchingDegrees.unique_neighbour
#print axioms Erdos132.NineMatchingDegrees.crossing_partners
