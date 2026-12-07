import NineFivePalette
import NinePhysicalDeletion
import NinePhysicalFrame

namespace Erdos132.NineSharpReduction

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.NinePhysicalFrame
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

abbrev Classify (m lo hi : Nat) := ∀c : Colouring m 4, Realizable c →
  ∃ j : Id, lo≤j.val ∧ j.val≤hi ∧ Nonempty (Embedding (packed m (codes j)) c)

abbrev count (m : Nat) (j : Id) (a : Fin 4) :=
  Fintype.card {t : Fin m×Fin m // t.1≠t.2 ∧ label (packed m (codes j)) t.1 t.2=a}/2

def SevenFrame (A : Finset Plane) (p : Fin 9 ≃ A) (d : Colouring 9 5) (red blue : Fin 5) : Prop :=
  ∃ K⊆A, K.card=7 ∧ ∃ j : Id,5471≤j.val ∧ j.val≤5506 ∧
    ∃ f : Frame (m:=7) A K p d red j, ∃ a : Fin 4,
      f.e.colour a=blue ∧ count 7 j a≤5 ∧
      ∃ i : Fin 7,∀k,i≠k → label (packed 7 (codes j)) i k≠a

def SixFrame (A : Finset Plane) (p : Fin 9 ≃ A) (L : Fin 5→ℝ)
    (d : Colouring 9 5) (red blue : Fin 5) : Prop :=
  ∃ (R B : NinePhysicalDeletion.Edges) (D : Finset Plane),
    NinePhysicalDeletion.Orientation A (L red) R ∧ NinePhysicalDeletion.Orientation A (L blue) B ∧
    R.card=3 ∧ B.card=3 ∧ ¬RareEdgeDeletion.Adjacent R ∧ ¬RareEdgeDeletion.Adjacent B ∧
    D⊆A ∧ D.card=3 ∧ (A\D).card=6 ∧
    (∀ e∈R,(e.1∈D ∧ e.2∈A\D) ∨ (e.2∈D ∧ e.1∈A\D)) ∧
    ∃ j : Id,5359≤j.val ∧ j.val≤5469 ∧
      ∃ f : Frame (m:=6) A (A\D) p d red j, ∃ a : Fin 4,f.e.colour a=blue ∧ count 6 j a≤1

theorem seven_frame (classify : Classify 7 5471 5506)
    (A : Finset Plane) (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5)
    (inj : Function.Injective L) (pos : ∀i,0≤L i) (real : Realizable d)
    (lengths : ∀i k,i≠k → dist (p i).val (p k).val=L (label d i k))
    (red blue : Fin 5) (diff : blue≠red) (old : NinePhysicalDeletion.Seven A (L red) (L blue)) :
    SevenFrame A p d red blue := by
  obtain ⟨K,sub,size,missing,budget,w,hw,isolated⟩ := old
  obtain ⟨j,⟨lo,hi⟩,⟨f⟩⟩ :=
    retain A K sub size p L d real lengths red missing (fun j => 5471≤j.val ∧ j.val≤5506)
      (fun c active => by obtain ⟨j,lo,hi,e⟩ := classify c active; exact ⟨j,⟨lo,hi⟩,e⟩)
  obtain ⟨a,eq⟩ := f.hues blue diff
  have counted := multiplicity f sub L inj pos lengths a
  rw [eq] at counted
  refine ⟨K,sub,size,j,lo,hi,f,a,eq,counted ▸ budget,?_⟩
  apply isolated_colour f sub L lengths a w hw
  simpa only [eq] using isolated

theorem six_frame (classify : Classify 6 5359 5469)
    (A : Finset Plane) (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5)
    (inj : Function.Injective L) (pos : ∀i,0≤L i) (real : Realizable d)
    (lengths : ∀i k,i≠k → dist (p i).val (p k).val=L (label d i k))
    (red blue : Fin 5) (diff : blue≠red) (old : NinePhysicalDeletion.Matching A (L red) (L blue)) :
    SixFrame A p L d red blue := by
  obtain ⟨R,B,D,r,b,rc,bc,rm,bm,sub,sz,os,cross,missing,one⟩ := old
  have inc : A\D⊆A := Finset.sdiff_subset
  obtain ⟨j,⟨lo,hi⟩,⟨f⟩⟩ :=
    retain A (A\D) inc os p L d real lengths red missing (fun j => 5359≤j.val ∧ j.val≤5469)
      (fun c active => by obtain ⟨j,lo,hi,e⟩ := classify c active; exact ⟨j,⟨lo,hi⟩,e⟩)
  obtain ⟨a,eq⟩ := f.hues blue diff
  have counted := multiplicity f inc L inj pos lengths a
  rw [eq] at counted
  exact ⟨R,B,D,r,b,rc,bc,rm,bm,sub,sz,os,cross,j,lo,hi,f,a,eq,counted ▸ one⟩

/-- A counterexample supplies a marked canonical six- or seven-site chart.
The three remaining colours have at least ten physical pairs apiece and
both exceptional colours together use at most six pairs. -/
theorem necessary (nine : TenDeletionGeometry.NineClassification)
    (six : Classify 6 5359 5469) (seven : Classify 7 5471 5506)
    (A : Finset Plane) (size : A.card=9) (bad : (rareDistances A).card<3) :
    ∃ (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5),
      Function.Injective L ∧ (∀ i,L i∈NineTenReduction.spectrum A) ∧ Realizable d ∧
      (∀i k,i≠k → dist (p i).val (p k).val=L (label d i k)) ∧
      (∀i,pairMultiplicity A (L i)=Fintype.card {t : Fin 9×Fin 9 // t.1≠t.2 ∧ label d t.1 t.2=i}/2) ∧
      (∀i : Fin 5,i.val<3 → 10≤pairMultiplicity A (L i)) ∧
      pairMultiplicity A (L 3)+pairMultiplicity A (L 4)≤6 ∧
      (SevenFrame A p d 4 3 ∨ SevenFrame A p d 3 4 ∨ SixFrame A p L d 4 3) := by
  obtain ⟨p,L,d,inj,palette,lengths,real,multiplicities,ordinary,small⟩ :=
    NineFivePalette.encoding nine A size bad
  have pos (i : Fin 5) : 0≤L i := by
    obtain ⟨⟨x,y⟩,_,h⟩ := mem_image.mp (palette i)
    exact h ▸ dist_nonneg
  have fp (i : Fin 5) : 0<pairMultiplicity A (L i) := CollinearRare.realized_pos (palette i)
  refine ⟨p,L,d,inj,palette,real,lengths,multiplicities,ordinary,small,?_⟩
  have alternatives := NinePhysicalDeletion.physical_split A size (L 4) (L 3)
    (inj.ne (by decide)) (fp 4) (fp 3) (by omega)
  rcases alternatives with first|second|matching
  · exact Or.inl (seven_frame seven A p L d inj pos real lengths 4 3 (by decide) first)
  · exact Or.inr (Or.inl (seven_frame seven A p L d inj pos real lengths 3 4 (by decide) second))
  · exact Or.inr (Or.inr (six_frame six A p L d inj pos real lengths 4 3 (by decide) matching))

end Erdos132.NineSharpReduction
#print axioms Erdos132.NineSharpReduction.seven_frame
#print axioms Erdos132.NineSharpReduction.six_frame
#print axioms Erdos132.NineSharpReduction.necessary
