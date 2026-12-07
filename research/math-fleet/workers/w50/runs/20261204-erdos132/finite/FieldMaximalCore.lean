import FieldFivePhysical

namespace Erdos132.FieldTables
open Finset
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FieldQuota (Root)
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

noncomputable def physicalCore (n : Nat) (x : Nat → Plane) : Finset Plane := by
  classical
  exact (Finset.range n).image x

theorem mem_physicalCore {n : Nat} {x : Nat → Plane} {p : Plane} :
    p∈physicalCore n x ↔ ∃ i<n,x i=p := by
  classical
  simp [physicalCore]

def avoids (B : Finset Plane) (diameter : ℝ) : Prop :=
  ∀ a∈B,∀ b∈B,a≠b → dist a b≠diameter

def MaximalAvoiding (A B : Finset Plane) (diameter : ℝ) : Prop :=
  avoids B diameter ∧ ∀ C, B⊆C → C⊆A → avoids C diameter → C=B

/-- Every site outside an inclusion-maximal diameter-independent subset has an
actual diameter edge back into that subset. -/
theorem diameter_neighbour {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (maximal : MaximalAvoiding A B D) {p : Plane} (hp : p∈A) (out : p∉B) :
    ∃ b∈B,dist p b=D := by
  classical
  by_contra! missing
  have extension : avoids (insert p B) D := by
    intro u hu v hv uv
    rcases Finset.mem_insert.mp hu with rfl|bu
    · rcases Finset.mem_insert.mp hv with rfl|bv
      · exact (uv rfl).elim
      · exact missing v bv
    · rcases Finset.mem_insert.mp hv with rfl|bv
      · simpa only [dist_comm u p] using missing u bu
      · exact maximal.1 u bu v bv uv
  have eq := maximal.2 (insert p B) (Finset.subset_insert _ _)
    (Finset.insert_subset_iff.mpr ⟨hp,sub⟩) extension
  exact out (eq ▸ Finset.mem_insert_self p B)

/-- Saturated physical cores use only a finite upper-triangle enumeration,
the original five distances of A and maximality for its diameter. -/
theorem exclude_maximal_physical (A : Finset Plane) (m : Model) (q : Root)
    (registered : Registered m q) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (x : Nat → Plane) (R : Nat → ℝ) (norm : NormalizedCore m x (fun k => (R k.val)^2))
    (four : m.palette.length=4) (sizeA : A.card=11)
    (sizeCore : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9)
    (sub : physicalCore m.n x⊆A) (distinct : ∀ i<m.n,∀ j<m.n,i≠j → x i≠x j)
    (maximal : MaximalAvoiding A (physicalCore m.n x) (R 4))
    (nonneg : ∀ k≤4,0≤R k) (top : ∀ k<4,R k<R 4)
    (all : ∀ u∈A,∀ v∈A,u≠v → ∃ k≤4,dist u v=R k)
    (rare : pairMultiplicity A (R 4)≤7) (popular : ∀ k<4,12≤pairMultiplicity A (R k)) : False := by
  classical
  let core := physicalCore m.n x
  let sites := A\core
  have inCore (i : Nat) (hi : i<m.n) : x i∈core := mem_physicalCore.mpr ⟨i,hi,rfl⟩
  have coreCard : core.card=m.n := by
    dsimp only [core,physicalCore]
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj e
    by_contra ne
    exact distinct i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) ne e
  have co : sites.card=11-m.n := by
    dsimp only [sites]
    rw [Finset.card_sdiff_of_subset sub,coreCard,sizeA]
  have outside (p : Plane) (hp : p∈sites) (i : Nat) (hi : i<m.n) : p≠x i := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hp).2 (inCore i hi)
  have cover (p : Plane) (hp : p∈A) : p∈sites ∨ ∃ i<m.n,x i=p := by
    by_cases h : p∈core
    · exact Or.inr (mem_physicalCore.mp h)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have hit (p : Plane) (hp : p∈sites) : ∃ i<m.n,dist p (x i)=R 4 := by
    obtain ⟨b,hb,e⟩ := diameter_neighbour sub maximal (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    obtain ⟨i,hi,rfl⟩ := mem_physicalCore.mp hb
    exact ⟨i,hi,e⟩
  exact exclude_five_physical A sites m q registered indexed x R norm four sizeA sizeCore co
    (fun _ hp => (Finset.mem_sdiff.mp hp).1) (fun i hi => sub (inCore i hi)) distinct
    outside cover hit nonneg top all rare popular

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.mem_physicalCore
#print axioms Erdos132.FieldTables.diameter_neighbour
#print axioms Erdos132.FieldTables.exclude_maximal_physical
