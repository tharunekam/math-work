import NineTenReduction
import PaletteEncoding
import CoverageCore
import CoverageCatalogue
import Mathlib.Data.Fin.SuccPred

namespace Erdos132.NinePhysicalFrame

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- An ordered copy of an induced physical subset with exactly the ambient
exceptional hue omitted. The three other hues need not occur on this subset. -/
structure Frame {m : Nat} (A K : Finset Plane) (p : Fin 9 ≃ A)
    (d : Colouring 9 5) (red : Fin 5) (j : Id) where
  e : Embedding (packed m (codes j)) d
  siteRange : ∀i : Fin 9,(p i).val∈K ↔ ∃t,e.site t=i
  omit : ∀c,e.colour c≠red
  hues : ∀c,c≠red → ∃a,e.colour a=c

private theorem colour_comm {m k : Nat} (d : Colouring m k) (i j : Fin m) :
    label d i j=label d j i := by simp only [label,min_comm i j,max_comm i j]

/-- Complete geometric reduction to the archived marked root, even when
one or more allowed colours never occurs in its interior. -/
theorem retain {m : Nat} (A K : Finset Plane) (sub : K⊆A) (size : K.card=m)
    (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5)
    (physical : Realizable d) (lengths : ∀i j, i≠j → dist (p i).val (p j).val=L (label d i j))
    (red : Fin 5) (missing : L red∉NineTenReduction.spectrum K) (P : Id→Prop)
    (classify : ∀c : Colouring m 4, Realizable c →
      ∃j : Id,P j ∧ Nonempty (Embedding (packed m (codes j)) c)) :
    ∃ j : Id, P j ∧ Nonempty (Frame (m:=m) A K p d red j) := by
  classical
  let order : Fin m ≃ K := (Finset.equivFinOfCardEq size).symm
  let inc : K ↪ A := ⟨fun q => ⟨q.val,sub q.property⟩, fun _ _ eq => Subtype.ext (congrArg Subtype.val eq)⟩
  let v : Fin m ↪ Fin 9 := order.toEmbedding.trans (inc.trans p.symm.toEmbedding)
  have pv (i : Fin m) : (p (v i)).val=(order i).val :=
    congrArg Subtype.val (p.apply_symm_apply (inc (order i)))
  have siteRange (x : Fin 9) : (p x).val ∈ K ↔ ∃i,v i=x := by
    constructor
    · intro inside
      let i := order.symm ⟨(p x).val,inside⟩
      refine ⟨i,p.injective (Subtype.ext ?_)⟩
      exact (pv i).trans (congrArg Subtype.val (order.apply_symm_apply ⟨(p x).val,inside⟩))
    · rintro ⟨i,rfl⟩
      rw [pv]
      exact (order i).property
  have chooseHue (i j : Fin m) (ne : i≠j) :
      ∃ h : Fin 4, red.succAbove h=label d (v i) (v j) := by
    apply Fin.exists_succAbove_eq
    intro eq
    apply missing
    have edge := lengths (v i) (v j) (v.injective.ne ne)
    simp only [eq,pv] at edge
    exact mem_image.mpr ⟨((order i).val,(order j).val),mem_offDiag.mpr
      ⟨(order i).property,(order j).property,(Subtype.val_injective.comp order.injective).ne ne⟩,edge⟩
  let c : Colouring m 4 := fun i j => if h : i≠j then (chooseHue i j h).choose else 0
  have direct (i j : Fin m) (h : i<j) : label d (v i) (v j)=red.succAbove (label c i j) := by
    simpa only [c,label,min_eq_left h.le,max_eq_right h.le,dif_pos h.ne]
      using (chooseHue i j h.ne).choose_spec.symm
  let embedded : Embedding c d := {
    site := v, colour := ⟨red.succAbove,Fin.succAbove_right_injective⟩
    edges := by
      intro i j ne
      rcases lt_or_gt_of_ne ne with h|h
      · exact direct i j h
      · exact (colour_comm _ _ _).trans ((direct j i h).trans (congrArg red.succAbove (colour_comm _ _ _))) }
  obtain ⟨j,prop,⟨canon⟩⟩ := classify c (restrict_realization embedded physical)
  let e := embedded.comp canon
  refine ⟨j,prop,⟨⟨e,?_,?_,?_⟩⟩⟩
  · intro x
    rw [siteRange]
    constructor
    · rintro ⟨i,eq⟩
      obtain ⟨z,hz⟩ := Finite.surjective_of_injective canon.site.injective i
      exact ⟨z,(congrArg v hz).trans eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨canon.site i,eq⟩
  · intro z
    exact Fin.succAbove_ne _ _
  · intro q nr
    obtain ⟨h,same⟩ := Fin.exists_succAbove_eq nr
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective canon.colour.injective h
    exact ⟨z,(congrArg red.succAbove hz).trans same⟩

/-- The canonical template's actual Euclidean subset numbering, inherited
from the ambient frame. -/
noncomputable def numbering {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A}
    {d : Colouring 9 5} {red : Fin 5} {j : Id}
    (f : Frame (m:=m) A K p d red j) (sub : K⊆A) : Fin m ≃ K := by
  let g (i : Fin m) : K := ⟨(p (f.e.site i)).val,(f.siteRange _).mpr ⟨i,rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro i k eq
    exact f.e.site.injective (p.injective (Subtype.ext (congrArg Subtype.val eq)))
  · intro k
    let v : A := ⟨k.val,sub k.property⟩
    let q := p.symm v
    have pq : (p q).val=k.val := congrArg Subtype.val (p.apply_symm_apply v)
    obtain ⟨i,eq⟩ := (f.siteRange q).mp (pq.symm ▸ k.property)
    exact ⟨i,Subtype.ext ((congrArg (fun z => (p z).val) eq).trans pq)⟩

theorem numbering_value {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A}
    {d : Colouring 9 5} {red : Fin 5} {j : Id}
    (f : Frame (m:=m) A K p d red j) (sub : K⊆A) (i : Fin m) :
    (numbering f sub i).val=(p (f.e.site i)).val := rfl

theorem frame_distance {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A}
    {d : Colouring 9 5} {red : Fin 5} {j : Id}
    (f : Frame (m:=m) A K p d red j) (sub : K⊆A) (L : Fin 5→ℝ)
    (lengths : ∀i k, i≠k → dist (p i).val (p k).val=L (label d i k))
    (i k : Fin m) (ne : i≠k) :
    dist (numbering f sub i).val (numbering f sub k).val =
      L (f.e.colour (label (packed m (codes j)) i k)) := by
  simp only [numbering_value]
  exact (lengths _ _ (f.e.site.injective.ne ne)).trans (congrArg L (f.e.edges i k ne))

theorem multiplicity {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A}
    {d : Colouring 9 5} {red : Fin 5} {j : Id}
    (f : Frame (m:=m) A K p d red j) (sub : K⊆A) (L : Fin 5→ℝ)
    (inj : Function.Injective L) (nonneg : ∀i,0≤L i)
    (lengths : ∀i k, i≠k → dist (p i).val (p k).val=L (label d i k))
    (a : Fin 4) : pairMultiplicity K (L (f.e.colour a)) =
      Fintype.card {t : Fin m×Fin m // t.1≠t.2 ∧ label (packed m (codes j)) t.1 t.2=a}/2 := by
  let x (r : Fin 4) := (L (f.e.colour r))^2
  have hx : Function.Injective x := by
    intro u v eq
    exact f.e.colour.injective (inj ((sq_eq_sq₀ (nonneg _) (nonneg _)).mp eq))
  refine PatternMultiplicity.pair_count K (numbering f sub) (packed m (codes j)) x hx ?_ (nonneg _) rfl
  intro i k lt
  have h := congrArg (fun y : ℝ => y^2) (frame_distance f sub L lengths i k lt.ne)
  simpa only [x,sqDist,label,min_eq_left lt.le,max_eq_right lt.le] using h

theorem isolated_colour {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A}
    {d : Colouring 9 5} {red : Fin 5} {j : Id}
    (f : Frame (m:=m) A K p d red j) (sub : K⊆A) (L : Fin 5→ℝ)
    (lengths : ∀i k, i≠k → dist (p i).val (p k).val=L (label d i k))
    (a : Fin 4) (w : Plane) (hw : w∈K)
    (isolated : ∀z∈K,w≠z → dist w z≠L (f.e.colour a)) :
    ∃i : Fin m, ∀k, i≠k → label (packed m (codes j)) i k≠a := by
  let row := numbering f sub
  let i := row.symm ⟨w,hw⟩
  have iw : (row i).val=w := congrArg Subtype.val (row.apply_symm_apply ⟨w,hw⟩)
  refine ⟨i,?_⟩
  intro k ne eq
  have diff : (row i).val≠(row k).val := (Subtype.val_injective.comp row.injective).ne ne
  have h := frame_distance f sub L lengths i k ne
  change dist (row i).val (row k).val=_ at h
  rw [iw,eq] at h
  exact isolated _ (row k).property (iw ▸ diff) h

end Erdos132.NinePhysicalFrame
#print axioms Erdos132.NinePhysicalFrame.retain
#print axioms Erdos132.NinePhysicalFrame.frame_distance
#print axioms Erdos132.NinePhysicalFrame.multiplicity
#print axioms Erdos132.NinePhysicalFrame.isolated_colour
