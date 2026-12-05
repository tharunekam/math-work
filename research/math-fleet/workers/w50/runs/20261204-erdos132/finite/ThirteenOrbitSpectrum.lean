import ThirteenOrbitGeometry
import ThirteenRepresentativeProfiles
import ThirteenExtremalRigidity

namespace Erdos132.ThirteenOrbitSpectrum

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane rareCount frequency_transport)
open Erdos132.ThirteenWordOrbit (Covered representative)
open Erdos132.RhombusPolarization (Realizes key)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

private theorem index_table :
    (List.finRange 325).map representative = Erdos132.ThirteenRepresentativeProfiles.profiles.map Prod.fst := by
  decide

private theorem extremal_table :
    (Erdos132.ThirteenRepresentativeProfiles.profiles.filter fun q => decide (q.2 ≤ 3)).map Prod.fst =
      Erdos132.ThirteenExtremalRigidity.profiles.map Prod.fst := by decide

private theorem select_ratios (i : Fin 325) (small : rareCount 13 7 (representative i) ≤ 3) :
    ∃ ratios : List ℕ, (representative i,ratios) ∈ Erdos132.ThirteenExtremalRigidity.profiles := by
  have named : representative i ∈ Erdos132.ThirteenRepresentativeProfiles.profiles.map Prod.fst := by
    rw [←index_table]
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  obtain ⟨⟨word,count⟩,mem,ident⟩ := List.mem_map.mp named
  change word=representative i at ident
  subst word
  have known := Erdos132.ThirteenRepresentativeProfiles.exact_profile mem
  have lower : count ≤ 3 := by
    change rareCount 13 7 (representative i)=count at known
    exact known ▸ small
  have reduced : representative i ∈ Erdos132.ThirteenExtremalRigidity.profiles.map Prod.fst := by
    rw [←extremal_table]
    exact List.mem_map.mpr ⟨(representative i,count),List.mem_filter.mpr ⟨mem,decide_eq_true lower⟩,rfl⟩
  obtain ⟨⟨word,ratios⟩,membership,ident⟩ := List.mem_map.mp reduced
  change word=representative i at ident
  subst word
  exact ⟨ratios,membership⟩

private def FullPalette (r : ℕ × List ℕ) : Prop :=
  (∀ i j : Vertex, i≠j → key r.1 i j < r.2.length) ∧
  ∀ a : Fin r.2.length, ∃ i j : Vertex, i≠j ∧ key r.1 i j=a.val

private instance (r : ℕ × List ℕ) : Decidable (FullPalette r) := by
  unfold FullPalette
  infer_instance

private theorem palette_table :
    Erdos132.ThirteenExtremalRigidity.profiles.all (fun r => decide (FullPalette r))=true := by decide

def squaredSpectrum (f : Vertex ↪ Plane) : Set ℝ :=
  {t | ∃ i j : Vertex, i≠j ∧ (dist (f i) (f j))^2=t}

private theorem unchanged (σ : Equiv.Perm Vertex) (f : Vertex ↪ Plane) :
    squaredSpectrum (σ.toEmbedding.trans f) = squaredSpectrum f := by
  ext t
  constructor
  · rintro ⟨i,j,ne,e⟩
    exact ⟨σ i,σ j,fun same => ne (σ.injective same),e⟩
  · rintro ⟨i,j,ne,e⟩
    refine ⟨σ.symm i,σ.symm j,fun same => ne (σ.symm.injective same),?_⟩
    change (dist (f (σ (σ.symm i))) (f (σ (σ.symm j))))^2=t
    simpa only [Equiv.apply_symm_apply] using e

private theorem measured_values {r : ℕ × List ℕ}
    (membership : r∈Erdos132.ThirteenExtremalRigidity.profiles) (f : Vertex ↪ Plane)
    (v : ℕ→ℝ) (real : Realizes r.1 f v) {scale : ℝ}
    (law : ∀ i : Fin r.2.length, v i.val=scale*(r.2.getD i.val 0 : ℝ)) :
    ∀ t : ℝ, t ∈ squaredSpectrum f ↔ ∃ a ∈ r.2, t=scale*(a : ℝ) := by
  have full : FullPalette r := of_decide_eq_true (List.all_eq_true.mp palette_table r membership)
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

/-- At most three actual rare lengths force one of two exact scaled squared spectra.
The only geometric input about the word is its edge-equality pattern. -/
theorem exact_spectrum {w : ℕ} (covered : Covered w) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code w e = code w g ↔ radius f e = radius f g)
    (small : (rareDistances (univ.map f)).card ≤ 3) :
    ∃ template : List ℕ, (template=[1,3,4,7,9,12] ∨ template=[1,3,4,7,9,12,13]) ∧
      ∃ s : ℝ, 0<s ∧ ∀ t : ℝ, t ∈ squaredSpectrum f ↔ ∃ a ∈ template, t=s*(a : ℝ) := by
  obtain ⟨i,σ,_,matchup⟩ := Erdos132.ThirteenWordOrbit.measured_representative covered f physical
  let g := σ.toEmbedding.trans f
  obtain ⟨data⟩ := Erdos132.EqualityPattern.encoding (representative i) 7 g matchup
  have upper := frequency_transport data
  change rareCount 13 7 (representative i) ≤ (rareDistances (univ.map (σ.toEmbedding.trans f))).card at upper
  rw [Erdos132.ReindexedPattern.same_sites] at upper
  obtain ⟨ratios,mem⟩ := select_ratios i (upper.trans small)
  obtain ⟨length,measured⟩ := Erdos132.EqualityPattern.palette_of_pattern (representative i) g matchup
  obtain ⟨v,real,_⟩ := Erdos132.RhombusPolarization.from_palette g length
    (fun a b hab => measured ⟨(a,b),hab⟩)
  obtain ⟨signature,scale,pos,law⟩ := Erdos132.ThirteenExtremalRigidity.scaled_palette mem g v real
  refine ⟨ratios.mergeSort,signature,scale,pos,?_⟩
  intro t
  have eq := measured_values mem g v real law t
  change t ∈ squaredSpectrum (σ.toEmbedding.trans f) ↔ _ at eq
  rw [unchanged] at eq
  simpa only [List.mem_mergeSort] using eq

end Erdos132.ThirteenOrbitSpectrum
#print axioms Erdos132.ThirteenOrbitSpectrum.exact_spectrum
