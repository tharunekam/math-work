import NineMatchingCross
import NineMatchingRows
import NinePhysicalWeights

namespace Erdos132.NineMatchingSystem
open Finset Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.FiveColourRejection
open Erdos132.NineExteriorGeometry Erdos132.RedMask Erdos132.NineHistogram Erdos132.NinePhysicalWeights
open Erdos132.NinePhysicalDeletion Erdos132.NineMatchingDegrees Erdos132.RareEdgeDeletion

abbrev Fresh {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (u : Fin 9) :=
  ∀i,e.site i≠u

noncomputable def col {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d)
    (x y : Fin 9) := inverseHue e (label d x y)

theorem col_comm {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (x y : Fin 9) :
    col e x y=col e y x := by simp only [col,label,min_comm x y,max_comm x y]

theorem red_digit {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d)
    (u : Fin 9) (i : Fin 6) : digit5 (radial e u) i.val=col e (e.site i) u := by
  rw [radial,digit_encode]
  rfl

structure System {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) : Prop where
  red : ∀u,Fresh e u → ∃!i : Fin 6, col e (e.site i) u=4
  same : ∀c : Fin 5,c=3 ∨ c=4 → ∀x y z : Fin 9,x≠y → x≠z →
    col e x y=c → col e x z=c → y=z
  blue : (oldCounts 6 root).blue=0 → ∀u,Fresh e u → ∃i : Fin 6,col e (e.site i) u=3
  no_red : ∀u v : Fin 9,Fresh e u → Fresh e v → u≠v → col e u v≠4

private theorem old_absent {root : Nat} (z : (oldCounts 6 root).blue=0) (i j : Fin 6) (ne : i≠j) :
    label (board 6 root) i j≠3 := by
  have ordered (a b : Fin 6) (lt : a<b) : board 6 root a b≠3 := by
    intro h
    have mem : 3∈triangle 6 (oldSlot 6 root) := by
      apply List.mem_flatMap.mpr
      refine ⟨a.val,List.mem_range.mpr a.isLt,List.mem_map.mpr ⟨b.val,?_,congrArg Fin.val h⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,decide_eq_true lt⟩
    exact List.not_mem_of_count_eq_zero z mem
  rcases lt_or_gt_of_ne ne with h|h
  · simpa only [label,min_eq_left h.le,max_eq_right h.le] using ordered i j h
  · simpa only [label,min_eq_right h.le,max_eq_left h.le] using ordered j i h

/-- A physical pair of sparse matchings gives the complete degree and
existence conditions on the three exterior vectors, with red fixed at 4
and blue at 3 in the normalized chart. -/
theorem build {A D : Finset Plane} (sub : D⊆A) (p : Fin 9 ≃ A) (L : Fin 5→ℝ)
    (inj : Function.Injective L) {d : Colouring 9 5}
    (lengths : ∀i j,i≠j → dist (p i).val (p j).val=L (label d i j))
    {root : Nat} (e : Embedding (board 6 root) d) (red blue : Fin 5)
    (er : e.colour 4=red) (eb : e.colour 3=blue)
    (old : ∀i : Fin 9,(p i).val∈A\D ↔ ∃a,e.site a=i)
    (R B : Edges) (fr : Orientation A (L red) R) (fb : Orientation A (L blue) B)
    (rm : ¬Adjacent R) (bm : ¬Adjacent B) (cr : R.card=D.card) (cb : B.card=D.card)
    (cross : ∀t∈R,(t.1∈D ∧ t.2∈A\D) ∨ (t.2∈D ∧ t.1∈A\D)) : System e := by
  classical
  let pt (i : Fin 9) := (p i).val
  have pi : Function.Injective pt := Subtype.val_injective.comp p.injective
  have pm (i : Fin 9) : pt i∈A := (p i).property
  have inside (i : Fin 6) : pt (e.site i)∈A\D := (old _).mpr ⟨i,rfl⟩
  have exterior (u : Fin 9) (h : Fresh e u) : pt u∈D := by
    by_contra no
    obtain ⟨i,same⟩ := (old u).mp (mem_sdiff.mpr ⟨pm u,no⟩)
    exact h i same
  have site (z : Plane) (h : z∈A\D) : ∃i : Fin 6,pt (e.site i)=z := by
    let u : A := ⟨z,(mem_sdiff.mp h).1⟩
    have atU : pt (p.symm u)=z := congrArg Subtype.val (p.apply_symm_apply u)
    obtain ⟨i,eq⟩ := (old (p.symm u)).mp (atU.symm ▸ h)
    exact ⟨i,(congrArg pt eq).trans atU⟩
  have hue (i j : Fin 9) (ne : i≠j) (a : Fin 5) :
      col e i j=a ↔ dist (pt i) (pt j)=L (e.colour a) := by
    have raw : e.colour (col e i j)=label d i j := (inverseHue e).symm_apply_apply _
    rw [lengths i j ne,←raw,inj.eq_iff,e.colour.injective.eq_iff]
  have mate (u : Fin 9) (fu : Fresh e u) (c : Fin 5) (len : ℝ) (corr : L (e.colour c)=len)
      (M : Edges) (fm : Orientation A len M) (mm : ¬Adjacent M) (cm : M.card=D.card)
      (crossed : ∀t∈M,(t.1∈D ∧ t.2∈A\D) ∨ (t.2∈D ∧ t.1∈A\D)) :
      ∃! i : Fin 6,col e (e.site i) u=c := by
    obtain ⟨z,⟨zOld,distZ⟩,only⟩ := crossing_partners fm mm cm sub crossed (pt u) (exterior u fu)
    obtain ⟨i,iz⟩ := site z zOld
    have hit : col e (e.site i) u=c := (hue _ _ (fu i) c).mpr (by rw [iz,dist_comm,corr,distZ])
    refine ⟨i,hit,?_⟩
    intro j other
    apply e.site.injective
    apply pi
    rw [iz]
    apply only (pt (e.site j))
    refine ⟨inside j,?_⟩
    rw [dist_comm,←corr]
    exact (hue _ _ (fu j) c).mp other
  refine ⟨fun u fu => mate u fu 4 (L red) (congrArg L er) R fr rm cr cross,?_,?_,?_⟩
  · intro c opt x y z xy xz cy cz
    have h1 := (hue x y xy c).mp cy
    have h2 := (hue x z xz c).mp cz
    apply pi
    rcases opt with rfl|rfl
    · rw [eb] at h1 h2
      exact unique_neighbour fb bm (pm x) (pm y) (pm z) (pi.ne xy) (pi.ne xz) h1 h2
    · rw [er] at h1 h2
      exact unique_neighbour fr rm (pm x) (pm y) (pm z) (pi.ne xy) (pi.ne xz) h1 h2
  · intro absent u fu
    have cover (t : Plane×Plane) (mem : t∈B) : t.1∈D ∨ t.2∈D := by
      by_contra! missed
      obtain ⟨ta,tb,ne,value⟩ := fb.edge mem
      obtain ⟨a,ha⟩ := site t.1 (mem_sdiff.mpr ⟨ta,missed.1⟩)
      obtain ⟨b,hb⟩ := site t.2 (mem_sdiff.mpr ⟨tb,missed.2⟩)
      have diff : a≠b := fun eq => ne (ha.symm.trans ((congrArg (fun j => pt (e.site j)) eq).trans hb))
      have tag : col e (e.site a) (e.site b)=3 := (hue _ _ (e.site.injective.ne diff) 3).mpr (by rw [ha,hb,eb,value])
      have arc := e.edges a b diff
      have raw : e.colour (col e (e.site a) (e.site b))=label d (e.site a) (e.site b) := (inverseHue e).symm_apply_apply _
      exact old_absent absent a b diff (e.colour.injective (arc.symm.trans (raw.symm.trans (congrArg e.colour tag))))
    exact (mate u fu 3 (L blue) (congrArg L eb) B fb bm cb (all_cross fb bm cb cover)).exists
  · intro u v fu fv uv eq
    obtain ⟨i,hit,_⟩ := mate u fu 4 (L red) (congrArg L er) R fr rm cr cross
    have h1 := (hue u v uv 4).mp eq
    have h2 := (hue (e.site i) u (fu i) 4).mp hit
    rw [er] at h1 h2
    have same := unique_neighbour fr rm (pm u) (pm v) (pm (e.site i)) (pi.ne uv)
      (pi.ne (Ne.symm (fu i))) h1 ((dist_comm _ _).trans h2)
    exact fv i (pi same).symm

end Erdos132.NineMatchingSystem
#print axioms Erdos132.NineMatchingSystem.red_digit
#print axioms Erdos132.NineMatchingSystem.build
