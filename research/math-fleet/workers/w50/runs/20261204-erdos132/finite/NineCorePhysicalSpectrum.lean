import ThirteenFullRigidity
import ThirteenNineOrbit
import ThirteenOrbitGeometry

namespace Erdos132.NineCorePhysicalSpectrum

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.RhombusPolarization (Realizes key)
open Erdos132.ThirteenFullRigidity (profiles)
open scoped Classical

set_option maxHeartbeats 40000000
set_option maxRecDepth 75000

def FullPalette (r : ℕ × List ℕ) : Prop :=
  (∀ i j : Vertex, i≠j → key r.1 i j < r.2.length) ∧
  ∀ a : Fin r.2.length, ∃ i j : Vertex, i≠j ∧ key r.1 i j=a.val

private instance (r : ℕ × List ℕ) : Decidable (FullPalette r) := by
  unfold FullPalette
  infer_instance

def common : List (ℕ × List ℕ) := profiles.filter fun r => decide (r.2.mergeSort=[1,3,4,7,9,12,13])
private theorem common_fast :
    common = profiles.filter (fun r => decide (r.2.insertionSort (· ≤ ·)=[1,3,4,7,9,12,13])) := by
  have sort (xs : List ℕ) : xs.mergeSort = xs.insertionSort (· ≤ ·) :=
    List.mergeSort_eq_insertionSort (· ≤ ·) xs
  simp only [common,sort]

private theorem full_table : common.all (fun r => decide (FullPalette r))=true := by
  rw [common_fast]
  decide +kernel
private theorem model_table : Erdos132.ThirteenNineOrbit.indices.all
    (fun i => decide (representative i ∈ common.map Prod.fst))=true := by
  rw [common_fast]
  decide +kernel

def squaredSpectrum (f : Vertex ↪ Plane) : Set ℝ :=
  {t | ∃ i j : Vertex, i≠j ∧ (dist (f i) (f j))^2=t}

theorem unchanged (σ : Equiv.Perm Vertex) (f : Vertex ↪ Plane) :
    squaredSpectrum (σ.toEmbedding.trans f) = squaredSpectrum f := by
  ext t
  constructor
  · rintro ⟨i,j,ne,e⟩
    exact ⟨σ i,σ j,fun same => ne (σ.injective same),e⟩
  · rintro ⟨i,j,ne,e⟩
    refine ⟨σ.symm i,σ.symm j,fun same => ne (σ.symm.injective same),?_⟩
    change (dist (f (σ (σ.symm i))) (f (σ (σ.symm j))))^2=t
    simpa only [Equiv.apply_symm_apply] using e

theorem measured_values {r : ℕ × List ℕ}
    (full : FullPalette r) (f : Vertex ↪ Plane)
    (v : ℕ→ℝ) (real : Realizes r.1 f v) {scale : ℝ}
    (law : ∀ i : Fin r.2.length, v i.val=scale*(r.2.getD i.val 0 : ℝ)) :
    ∀ t : ℝ, t ∈ squaredSpectrum f ↔ ∃ a ∈ r.2, t=scale*(a : ℝ) := by
  intro t
  constructor
  · rintro ⟨i,j,ne,tval⟩
    have bound := full.1 i j ne
    refine ⟨r.2.getD (key r.1 i j) 0, ?_, tval.symm.trans ((real i j).trans (law ⟨_,bound⟩))⟩
    exact List.mem_iff_getElem.mpr ⟨_,bound,List.getElem_eq_getD 0⟩
  · rintro ⟨a,amem,tval⟩
    obtain ⟨k,bound,index⟩ := List.mem_iff_getElem.mp amem
    obtain ⟨i,j,ne,e⟩ := full.2 ⟨k,bound⟩
    have aeq : r.2.getD k 0=a := (List.getElem_eq_getD (h:=bound) 0).symm.trans index
    refine ⟨i,j,ne,?_⟩
    calc
      (dist (f i) (f j))^2 = v (key r.1 i j) := real i j
      _ = v k := congrArg v e
      _ = scale*(r.2.getD k 0 : ℝ) := law ⟨k,bound⟩
      _ = t := by rw [aeq,tval]

/-- Every model among the 86 classes selected by the nine-site matching branch
has all seven displayed positive squared distances at one common scale. -/
theorem exact {w : ℕ} (included : Erdos132.ThirteenNineOrbit.Included w) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code w e=code w g ↔ radius f e=radius f g) :
    ∃ scale : ℝ, 0<scale ∧ ∀ t : ℝ,
      t ∈ squaredSpectrum f ↔ ∃ a ∈ ([1,3,4,7,9,12,13] : List ℕ), t=scale*(a : ℝ) := by
  obtain ⟨i,selected,c,cert⟩ := included
  have rootmem : representative i∈common.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp model_table i selected)
  obtain ⟨⟨word,ratios⟩,group,ident⟩ := List.mem_map.mp rootmem
  change word=representative i at ident
  subst word
  have full := (of_decide_eq_true (List.all_eq_true.mp full_table (representative i,ratios) group) :
    FullPalette (representative i,ratios))
  obtain ⟨member,sig⟩ := List.mem_filter.mp group
  have sorted : ratios.mergeSort=[1,3,4,7,9,12,13] := of_decide_eq_true sig
  let σ := Erdos132.ThirteenWordOrbit.permutation cert
  let g := σ.toEmbedding.trans f
  have matching := Erdos132.ReindexedPattern.reindexed σ (Erdos132.ThirteenWordOrbit.matches cert) f physical
  obtain ⟨length,measured⟩ := Erdos132.EqualityPattern.palette_of_pattern (representative i) g matching
  obtain ⟨v,real,_⟩ := Erdos132.RhombusPolarization.from_palette g length
    (fun a b hab => measured ⟨(a,b),hab⟩)
  obtain ⟨scale,pos,law⟩ := Erdos132.ThirteenFullRigidity.scaled member g v real
  refine ⟨scale,pos,?_⟩
  intro t
  have eq := measured_values full g v real law t
  change t∈squaredSpectrum (σ.toEmbedding.trans f) ↔ _ at eq
  rw [unchanged] at eq
  rw [←sorted]
  simpa only [List.mem_mergeSort] using eq

end Erdos132.NineCorePhysicalSpectrum
#print axioms Erdos132.NineCorePhysicalSpectrum.exact
