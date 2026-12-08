import SixMeasuredSites
import SixPinUnsortedBoundary

namespace Erdos132.SixPinMeasurements

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PlanarGram (sqDist)
open Erdos132.DirectSixNormalization (Drawing)

/-- Four globally available distances include the entire sparse six-site
spectrum. The fifth ambient distance is kept separately for relabeling. -/
structure SplitPalette (A B : Finset Plane) where
  old : Fin 4 ↪ ℝ
  missing : ℝ
  old_pos : ∀i,0<old i
  missing_pos : 0<missing
  apart : ∀i,old i≠missing
  covers : ∀d∈spectrum A,d=missing ∨ ∃i,old i=d
  pins : ∀d∈spectrum B,∃i,old i=d

private theorem pos_distance {T : Finset Plane} {d : ℝ} (h : d∈spectrum T) : 0<d := by
  obtain ⟨⟨x,y⟩,inSet,eq⟩:=mem_image.mp h
  exact eq ▸ dist_pos.mpr (mem_offDiag.mp inSet).2.2

private theorem restrict_spectrum {A B : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro x hx
  obtain ⟨⟨p,q⟩,mem,eq⟩:=mem_image.mp hx
  obtain ⟨hp,hq,ne⟩:=mem_offDiag.mp mem
  exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨sub hp,sub hq,ne⟩,eq⟩

theorem split_exists {A B : Finset Plane} (sub : B⊆A) (all : (spectrum A).card=5)
    (few : (spectrum B).card≤4) : Nonempty (SplitPalette A B) := by
  classical
  obtain ⟨t,ambient,absent⟩:=exists_mem_notMem_of_card_lt_card (show (spectrum B).card<(spectrum A).card by omega)
  let choices:=(spectrum A).erase t
  have four : choices.card=4 := by rw [show choices=(spectrum A).erase t from rfl,card_erase_of_mem ambient,all]
  let e : ↥choices ≃ Fin 4:=Finset.equivFinOfCardEq four
  let old : Fin 4 ↪ ℝ:=⟨fun i=>(e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
  have listed {d : ℝ} (mem : d∈choices) : ∃i,old i=d := by
    let z:↥choices:=⟨d,mem⟩
    exact ⟨e z,congrArg Subtype.val (e.symm_apply_apply z)⟩
  refine ⟨⟨old,t,fun i=>pos_distance (mem_erase.mp (e.symm i).property).2,
    pos_distance ambient,fun i=>(mem_erase.mp (e.symm i).property).1,?_,?_⟩⟩
  · intro d hd
    by_cases eq : d=t
    · exact Or.inl eq
    · exact Or.inr (listed (mem_erase.mpr ⟨eq,hd⟩))
  · intro d hd
    exact listed (mem_erase.mpr ⟨fun eq=>absent (eq ▸ hd),restrict_spectrum sub hd⟩)

def oldColor (i : Fin 4) : Fin 5 := ⟨i.val,by omega⟩

def SplitPalette.fullValue {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4)) (c : Fin 5) : ℝ :=
  if h : c.val<4 then p.old (e ⟨c.val,h⟩) else p.missing

theorem SplitPalette.full_old {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    p.fullValue e (oldColor i)=p.old (e i) := dif_pos i.isLt

theorem SplitPalette.full_last {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4)) :
    p.fullValue e 4=p.missing := dif_neg (by decide)

theorem SplitPalette.full_positive {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4)) (c : Fin 5) :
    0<p.fullValue e c := by
  unfold SplitPalette.fullValue
  split
  · exact p.old_pos _
  · exact p.missing_pos

theorem SplitPalette.full_one {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4)) :
    Function.Injective (p.fullValue e) := by
  intro a b eq
  unfold SplitPalette.fullValue at eq
  by_cases ha : a.val<4
  · by_cases hb : b.val<4
    · simp only [dif_pos ha,dif_pos hb] at eq
      exact Fin.ext (congrArg Fin.val (e.injective (p.old.injective eq)))
    · simp only [dif_pos ha,dif_neg hb] at eq
      exact False.elim (p.apart _ eq)
  · by_cases hb : b.val<4
    · simp only [dif_neg ha,dif_pos hb] at eq
      exact False.elim (p.apart _ eq.symm)
    · apply Fin.ext
      omega

theorem SplitPalette.full_covers {A B} (p : SplitPalette A B) (e : Equiv.Perm (Fin 4))
    {d : ℝ} (seen : d∈spectrum A) : ∃c,p.fullValue e c=d := by
  rcases p.covers d seen with eq|⟨i,old⟩
  · exact ⟨4,(p.full_last e).trans eq.symm⟩
  · refine ⟨oldColor (e.symm i),?_⟩
    rw [p.full_old,e.apply_symm_apply,old]

noncomputable def SplitPalette.squared {A B} (p : SplitPalette A B) (c : Fin 4) : ℝ := (p.old c)^2

theorem SplitPalette.squared_inj {A B} (p : SplitPalette A B) : Function.Injective p.squared := by
  intro c d eq
  change (p.old c)^2=(p.old d)^2 at eq
  apply p.old.injective
  have product : (p.old c-p.old d)*(p.old c+p.old d)=0 := by nlinarith only [eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (ne_of_gt (add_pos (p.old_pos c) (p.old_pos d))))

theorem SplitPalette.squared_ne {A B} (p : SplitPalette A B) (c : Fin 4) : p.squared c≠0 :=
  ne_of_gt (pow_pos (p.old_pos c) _)

theorem SplitPalette.distances {A B} (p : SplitPalette A B) (x : Plane) (hx : x∈B)
    (y : Plane) (hy : y∈B) (ne : x≠y) : ∃c,sqDist x y=p.squared c := by
  have actual : dist x y∈spectrum B :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  obtain ⟨c,eq⟩:=p.pins _ actual
  exact ⟨c,congrArg (fun t : ℝ=>t^2) eq.symm⟩

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.split_exists
#print axioms Erdos132.SixPinMeasurements.SplitPalette.full_one
#print axioms Erdos132.SixPinMeasurements.SplitPalette.full_covers
#print axioms Erdos132.SixPinMeasurements.SplitPalette.squared_inj
#print axioms Erdos132.SixPinMeasurements.SplitPalette.distances
