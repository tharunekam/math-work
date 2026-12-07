import DiskBoundaryWitnesses
import FiniteVisibility
import FiniteVisibilityLabels

namespace Erdos132.DiskSampling
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec sq witnesses_card)

noncomputable def radius (x w : Vec) : ℝ := Real.sqrt (sq (x-w))

theorem radius_nonneg (x w : Vec) : 0≤radius x w := Real.sqrt_nonneg _

theorem radius_sq (x w : Vec) : (radius x w)^2=sq (x-w) := by
  apply Real.sq_sqrt
  dsimp [sq,DiskBoundaryOrder.dot]
  nlinarith only [sq_nonneg (x.1-w.1),sq_nonneg (x.2-w.2)]

/-- Fix one primary hit at each light site; each remaining hit is a separate
partner. Independent labels either activate one of the palette radii or omit
the centre. A successful primary/partner pair creates a disk-boundary witness. -/
theorem partner_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (W : Finset Vec) (A : Finset (Vec×↥W)) (P : Finset ℝ)
    (pivot : Vec→↥W) (blockers : Vec→Finset ↥W)
    (active : Finset L) (encode : ℝ→L) (value : L→ℝ) (J : ℕ)
    (lab : Fintype.card L=2*active.card*J)
    (encoding : ∀r∈P,encode r∈active ∧ value (encode r)=r)
    (radii : ∀l∈active,value l∈P)
    (data : ∀p∈A,pivot p.1≠p.2 ∧
      radius p.1 (pivot p.1:Vec)∈P ∧ radius p.1 (p.2:Vec)∈P ∧
      pivot p.1∈blockers p.1 ∧ p.2∈blockers p.1)
    (light : ∀p∈A,(blockers p.1).card≤J)
    (below : ∀p∈A,∀i:↥W,i∉blockers p.1→∀r∈P,radius p.1 (i:Vec)<r) :
    A.card≤8*active.card^2*J*W.card := by
  classical
  let Lab := ↥W→L
  let matchLabel (x : Vec) (i : ↥W) := encode (radius x (i:Vec))
  let hit (p : Vec×↥W) (σ : Lab) : Prop :=
    σ (pivot p.1)=matchLabel p.1 (pivot p.1) ∧ σ p.2=matchLabel p.1 p.2 ∧
      ∀i∈blockers p.1,i≠pivot p.1→i≠p.2→σ i∉active
  let sel (σ : Lab) := (univ : Finset ↥W).filter (fun i=>σ i∈active)
  have survive (p : Vec×↥W) (hp : p∈A) :
      (univ : Finset Lab).card≤(8*active.card^2*J^2)*((univ : Finset Lab).filter (hit p)).card := by
    let F : Finset ↥W := {pivot p.1,p.2}
    let G := blockers p.1 \ F
    have fg : Disjoint F G := by
      apply disjoint_left.mpr
      intro i hf hg
      exact (mem_sdiff.mp hg).2 hf
    have two : F.card=2 := card_pair (data p hp).1
    have bound := FiniteVisibility.pair_visibility F G active (matchLabel p.1) fg two J
      ((card_le_card sdiff_subset).trans (light p hp)) lab Fintype.card_pos
    have incl : FiniteVisibility.assignments F G active (matchLabel p.1) ⊆ univ.filter (hit p) := by
      intro σ hσ
      have all := Fintype.mem_piFinset.mp hσ
      have fixed (i : ↥W) (mem : i∈F) : σ i=matchLabel p.1 i := by
        simpa [mem] using all i
      refine mem_filter.mpr ⟨mem_univ _,fixed _ (by simp [F]),fixed _ (by simp [F]),?_⟩
      intro i hb ne₁ ne₂
      have nf : i∉F := by simp [F,ne₁,ne₂]
      have bg : i∈G := mem_sdiff.mpr ⟨hb,nf⟩
      simpa [nf,bg] using all i
    rw [card_univ]
    exact bound.trans (Nat.mul_le_mul_left _ (card_le_card incl))
  have cap (σ : Lab) (_ : σ∈(univ : Finset Lab)) :
      (A.filter (fun p=>hit p σ)).card≤2*(sel σ).card := by
    let E := A.filter (fun p=>hit p σ)
    let Y := E.image Prod.fst
    let D := (sel σ).image (fun i : ↥W=>(i:Vec))
    let rad (w : Vec) := if h:w∈W then value (σ ⟨w,h⟩) else 0
    have atCentre (i : ↥W) : rad (i:Vec)=value (σ i) := by simp [rad,i.property]
    have met {p : Vec×↥W} (hp : p∈E) :
        σ (pivot p.1)∈active ∧ value (σ (pivot p.1))=radius p.1 (pivot p.1:Vec) ∧
        σ p.2∈active ∧ value (σ p.2)=radius p.1 (p.2:Vec) := by
      obtain ⟨pr,h₁,h₂,_⟩ := mem_filter.mp hp
      obtain ⟨_,first,last,_,_⟩ := data p pr
      rw [h₁,h₂]
      obtain ⟨m₁,v₁⟩ := encoding _ first
      obtain ⟨m₂,v₂⟩ := encoding _ last
      exact ⟨m₁,v₁,m₂,v₂⟩
    have unique : Set.InjOn Prod.fst (↑E : Set (Vec×↥W)) := by
      rintro ⟨x,i⟩ hi ⟨y,j⟩ hj eq
      change x=y at eq
      subst y
      have m := (met hj).2.2.1
      obtain ⟨pr,_,_,rules⟩ := mem_filter.mp hi
      obtain ⟨diff,_,_,_,block⟩ := data (x,j) (mem_filter.mp hj).1
      have ij : j=i := by
        by_contra ne
        exact rules j block (Ne.symm diff) ne m
      rw [ij]
    have cy : Y.card=E.card := card_image_of_injOn unique
    have contained (x : Vec) (hx : x∈Y) (w : Vec) (hw : w∈D) :
        sq (x-w)≤(rad w)^2 := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hs,rfl⟩ := mem_image.mp hw
      have act := (mem_filter.mp hs).2
      have eqs := met hp
      rw [←radius_sq,atCentre]
      by_cases a : i=pivot p.1
      · rw [a,eqs.2.1]
      by_cases b : i=p.2
      · rw [b,eqs.2.2.2]
      have nob : i∉blockers p.1 := fun hb=>(mem_filter.mp hp).2.2.2 i hb a b act
      have lower := below p (mem_filter.mp hp).1 i nob _ (radii _ act)
      have nonneg := radius_nonneg p.1 (i:Vec)
      exact (sq_le_sq₀ nonneg (nonneg.trans lower.le)).mpr lower.le
    have doubleHit (x : Vec) (hx : x∈Y) :
        ∃u∈D,∃v∈D,u≠v ∧ sq (x-u)=(rad u)^2 ∧ sq (x-v)=(rad v)^2 := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨first,v₁,last,v₂⟩ := met hp
      refine ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,first⟩),
        _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,last⟩),?_,?_,?_⟩
      · intro eq
        exact (data p (mem_filter.mp hp).1).1 (Subtype.ext eq)
      · rw [←radius_sq,atCentre,v₁]
      · rw [←radius_sq,atCentre,v₂]
    have disk := witnesses_card Y D rad contained doubleHit
    rw [←cy]
    exact disk.trans (Nat.mul_le_mul_left 2 card_image_le)
  have sample := FiniteVisibility.total_selected (C:=↥W) active J lab
  have weight : (2*J)*(∑σ∈(univ : Finset Lab),(sel σ).card)≤(univ : Finset Lab).card*W.card := by
    simpa only [card_univ,Fintype.card_coe] using sample.le
  exact FiniteVisibility.pair_bound A (univ : Finset Lab) univ_nonempty hit
    (fun σ=>(sel σ).card) active.card J W.card survive cap weight

end Erdos132.DiskSampling
#print axioms Erdos132.DiskSampling.partner_bound
