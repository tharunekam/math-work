import W57DisplacementCluster
import W57EndpointDistance
import W57LocalDifferences
import Mathlib.Logic.Equiv.Fin.Basic

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.EndpointColors

open W57.DisplacementCluster

private theorem represented {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    ∃ u ∈ oriented C, Erdos99.toC (u.1 - u.2) = z := Finset.mem_image.mp hz

/-- The oriented diameter endpoints for a vector in the image. -/
noncomputable def endpoints (C : Finset ℝ²) (z : ℂ) : ℝ² × ℝ² :=
  if h : z ∈ vectors C then Classical.choose (represented h) else (0, 0)

theorem endpoints_spec {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    endpoints C z ∈ oriented C ∧
      Erdos99.toC ((endpoints C z).1 - (endpoints C z).2) = z := by
  classical
  simpa only [endpoints, dif_pos hz] using Classical.choose_spec (represented hz)

/-- The color records the ordered pair of endpoint labels. The value away
from the diameter displacement set uses the label of the origin. -/
noncomputable def color {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (z : ℂ) : Fin (k*k) :=
  finProdFinEquiv (label (endpoints C z).1, label (endpoints C z).2)

/-- Complex increments between sites with the same label at distance at most R. -/
noncomputable def increments {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (R : ℝ) :
    Finset ℂ :=
  ((C ×ˢ C).filter (fun u => label u.1 = label u.2 ∧ ‖u.1-u.2‖ ≤ R)).image
    (fun u => Erdos99.toC (u.1-u.2))

theorem mem_increments_iff {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k} {R : ℝ} {u : ℂ} :
    u ∈ increments C label R ↔
      ∃ p ∈ C, ∃ q ∈ C, label p = label q ∧ ‖p-q‖ ≤ R ∧ Erdos99.toC (p-q) = u := by
  classical
  constructor
  · intro hu
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp hu
    obtain ⟨hmem,hl,hr⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
    exact ⟨p,hp,q,hq,hl,hr,he⟩
  · rintro ⟨p,hp,q,hq,hl,hr,he⟩
    exact Finset.mem_image.mpr ⟨(p,q),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hl,hr⟩,he⟩

/-- Differences of two short within-label increments. -/
noncomputable def alphabet {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (R : ℝ) : Finset ℂ :=
  ((increments C label R) ×ˢ (increments C label R)).image (fun u => u.1-u.2)

private theorem close_increment_data {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} {R : ℝ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ R) :
    let p := endpoints C z
    let q := endpoints C w
    label q.1 = label p.1 ∧ label q.2 = label p.2 ∧
      ‖q.1-p.1‖ ≤ R ∧ ‖q.2-p.2‖ ≤ R ∧
      Erdos99.toC (q.1-p.1) - Erdos99.toC (q.2-p.2) = w-z := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨hp,hpz⟩ := endpoints_spec hz
  obtain ⟨hq,hqw⟩ := endpoints_spec hw
  change p ∈ oriented C at hp
  change q ∈ oriented C at hq
  change Erdos99.toC (p.1-p.2) = z at hpz
  change Erdos99.toC (q.1-q.2) = w at hqw
  obtain ⟨hpC,_,hpdiam⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqC,_,hqdiam⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hpC
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hqC
  have hlabels : (label p.1, label p.2) = (label q.1, label q.2) :=
    finProdFinEquiv.injective he
  have h₁ : dist q.1 p.2 ≤ dist q.1 q.2 := by
    rw [hqdiam]
    exact dist_le_diam_of_mem C.finite_toSet.isBounded hq₁ hp₂
  have h₂ : dist p.1 q.2 ≤ dist p.1 p.2 := by
    rw [hpdiam]
    exact dist_le_diam_of_mem C.finite_toSet.isBounded hp₁ hq₂
  obtain ⟨hstart,hend⟩ := W57.DiameterVectors.endpoint_distances_le h₁ h₂
  have hlen : ‖(q.1-q.2)-(p.1-p.2)‖ = dist z w := by
    calc
      _ = ‖Erdos99.toC ((q.1-q.2)-(p.1-p.2))‖ := (Erdos99.toC.norm_map _).symm
      _ = ‖w-z‖ := by rw [map_sub, hqw, hpz]
      _ = dist z w := by rw [dist_comm z w, dist_eq_norm]
  refine ⟨congrArg Prod.fst hlabels.symm, congrArg Prod.snd hlabels.symm, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact hstart.trans (hlen.le.trans hclose)
  · rw [← dist_eq_norm]
    exact hend.trans (hlen.le.trans hclose)
  · calc
      _ = Erdos99.toC ((q.1-p.1)-(q.2-p.2)) := (map_sub _ _ _).symm
      _ = Erdos99.toC ((q.1-q.2)-(p.1-p.2)) := by congr 1 <;> abel
      _ = _ := by rw [map_sub, hqw, hpz]

/-- The difference of equally colored nearby diameter vectors lies in the
finite alphabet. The estimate holds at any prescribed cutoff. -/
theorem mem_alphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} {R : ℝ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ R) :
    w-z ∈ alphabet C label R := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (endpoints_spec hz).1).1
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (endpoints_spec hw).1).1
  have hstart : Erdos99.toC (q.1-p.1) ∈ increments C label R :=
    mem_increments_iff.mpr ⟨q.1,hq₁,p.1,hp₁,h₁,hs,rfl⟩
  have hend : Erdos99.toC (q.2-p.2) ∈ increments C label R :=
    mem_increments_iff.mpr ⟨q.2,hq₂,p.2,hp₂,h₂,ht,rfl⟩
  exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hstart, hend⟩, hstep⟩

theorem mem_alphabet_of_short {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w)
    (hclose : dist z w < 13 * ((k*k : ℕ) : ℝ)) :
    w-z ∈ alphabet C label (13 * ((k*k : ℕ) : ℝ)) :=
  mem_alphabet_of_color_eq hz hw he hclose.le


/-- The union only ranges over the short increments realized in the supplied patches. -/
noncomputable def patchIncrements {k : ℕ} (X : Fin k → Finset ℂ) (L : ℝ) : Finset ℂ :=
  Finset.univ.biUnion (fun i => W57.LocalDifferences.shortDifferences (X i) L)

noncomputable def patchAlphabet {k : ℕ} (X : Fin k → Finset ℂ) (L : ℝ) : Finset ℂ :=
  (patchIncrements X L ×ˢ patchIncrements X L).image (fun u => u.1-u.2)

/-- Only the endpoints of the original diameter chords must belong to their
labeled patches. All other sites of C are unrestricted. -/
theorem mem_patchAlphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {X : Fin k → Finset ℂ} {z w : ℂ} {L : ℝ}
    (hcover : ∀ u ∈ oriented C, Erdos99.toC u.1 ∈ X (label u.1) ∧
      Erdos99.toC u.2 ∈ X (label u.2))
    (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ L) :
    w-z ∈ patchAlphabet X L := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := hcover p (endpoints_spec hz).1
  obtain ⟨hq₁,hq₂⟩ := hcover q (endpoints_spec hw).1
  have hmem {a b : ℝ²} (ha : Erdos99.toC a ∈ X (label a))
      (hb : Erdos99.toC b ∈ X (label b)) (hl : label a = label b) (hd : ‖a-b‖ ≤ L) :
      Erdos99.toC (a-b) ∈ patchIncrements X L := by
    apply Finset.mem_biUnion.mpr
    refine ⟨label a, Finset.mem_univ _, W57.LocalDifferences.mem_shortDifferences.mpr ?_⟩
    refine ⟨⟨Erdos99.toC a, ha, Erdos99.toC b, ?_, (map_sub _ _ _).symm⟩, ?_⟩
    · rw [hl]
      exact hb
    · rw [Erdos99.toC.norm_map]
      exact hd
  have hstart := hmem hq₁ hp₁ h₁ hs
  have hend := hmem hq₂ hp₂ h₂ ht
  exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hstart, hend⟩, hstep⟩

end W57.EndpointColors

#print axioms W57.EndpointColors.mem_patchAlphabet_of_color_eq
