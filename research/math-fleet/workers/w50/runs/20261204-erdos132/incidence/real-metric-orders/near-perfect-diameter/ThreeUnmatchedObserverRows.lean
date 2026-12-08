import ThreeUnmatchedCoreMoment
import DiameterEndpointThreshold

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry (saturated_fibers)
open Erdos132.ConstantDistanceMoment (moment center moment_iff)
open Erdos132.DiametralSites (endpoints)
open OMA.S_erdos_132 (rareDistances)

/-- Computing a squared-distance moment for an arbitrary (possibly external)
observer from a palette of permitted positive physical spoke distances. -/
theorem observer_moment_from_palette (T : Finset Plane) (x : Plane) (L : Finset ℝ)
    (allowed : ∀p∈T,dist x p∈L) :
    moment T x=∑d∈L,((T.filter (fun p=>dist x p=d)).card:ℝ)*d^2 := by
  classical
  change (∑p∈T,dist x p^2)=_
  calc
    _ = ∑p∈T,∑d∈L,if dist x p=d then d^2 else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_eq_single (dist x p)]
      · simp
      · intro d _ ne;simp [ne.symm]
      · intro absent;exact (absent (allowed p hp)).elim
    _ = ∑d∈L,∑p∈T,if dist x p=d then d^2 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [←sum_filter]
      simp [nsmul_eq_mul]

/-- At least two globally diameter-free outsiders either include an observer
seeing three matched endpoints at one radius, or every such outsider has the
same doubled short palette and lies on the same circle about the core centroid. -/
theorem three_unmatched_free_observer_rows (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    2≤(S\endpoints S D).card ∧
    ((∃x∈S\endpoints S D,∃d∈(spectrum S).erase D,3≤((ends a).filter (fun p=>dist x p=d)).card) ∨
    ∃R : ℝ,∀x∈S\endpoints S D,dist x (center (ends a))=R ∧
      ∀d∈(spectrum S).erase D,((ends a).filter (fun p=>dist x p=d)).card=2) := by
  classical
  let T := ends a
  let E := S\endpoints S D
  let B := (spectrum S).erase D
  let i : Fin m := ⟨0,by omega⟩
  have diff : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have pos : 0<D := (pairs i) ▸ dist_pos.mpr diff
  have dmem : D∈spectrum S := mem_image.mpr ⟨(a (i,false),a (i,true)),
    mem_offDiag.mpr ⟨inside _,inside _,diff⟩,pairs i⟩
  have freeN := (diameter_free_cardinality S D (by omega) pos upper scarce).1
  change 2≤E.card at freeN
  refine ⟨freeN,?_⟩
  by_cases triple : ∃x∈E,∃d∈B,3≤(T.filter (fun p=>dist x p=d)).card
  · exact Or.inl triple
  apply Or.inr
  have count := (three_unmatched_surplus S m many size D a inside pairs upper scarce).1
  have nB : B.card=m := by dsimp only [B];rw [card_erase_of_mem dmem,count];omega
  have nT : T.card=2*m := ends_card a
  have sub : T⊆S := ends_subset inside
  have cov := covered_ends pairs
  have allow (x : Plane) (xe : x∈E) (p : Plane) (pt : p∈T) : dist x p∈B := by
    obtain ⟨xs,inactive⟩ := mem_sdiff.mp xe
    have free (q : Plane) (qs : q∈S) : dist x q≠D :=
      fun h=>inactive (mem_filter.mpr ⟨xs,q,qs,h⟩)
    have sep : x≠p := by
      intro eq
      obtain ⟨z,zt,diam⟩ := cov p pt
      exact free z (sub zt) (eq.symm ▸ diam)
    exact mem_erase.mpr ⟨free p (sub pt),mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨xs,sub pt,sep⟩,rfl⟩⟩
  have rows (x : Plane) (xe : x∈E) : ∀d∈B,(T.filter (fun p=>dist x p=d)).card=2 :=
    saturated_fibers T B (fun p=>dist x p) (allow x xe) (by omega) (by
      intro d hd
      by_contra! fail
      exact triple ⟨x,xe,d,hd,by omega⟩)
  have sum (x : Plane) (xe : x∈E) : moment T x=∑d∈B,(2:ℝ)*d^2 := by
    rw [observer_moment_from_palette T x B (allow x xe)]
    exact sum_congr rfl (fun d hd=>by rw [rows x xe d hd];norm_num)
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0<E.card)
  refine ⟨dist w (center T),?_⟩
  intro x xe
  have live : T.Nonempty := card_pos.mp (by omega)
  exact ⟨(moment_iff T live x w).mp ((sum x xe).trans (sum w hw).symm),rows x xe⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.observer_moment_from_palette
#print axioms Erdos132.NearPerfectMatching.three_unmatched_free_observer_rows
