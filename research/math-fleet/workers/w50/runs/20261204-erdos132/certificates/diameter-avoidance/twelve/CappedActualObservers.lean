import CappedObserverInputs
import CappedRealStar

noncomputable section
namespace Erdos132.CappedStar
open Finset Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FourCoefficient
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)

/-- Label the seven measured spokes and locate the diameter neighbour guaranteed by maximality. -/
theorem measure_observer (c : Kind) {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (z : Plane) (hz : z∈A \ physicalCore 7 x) :
    ∃ h : Fin 7→Nat, (∀i,h i≤4) ∧ (4∈Finset.univ.image h) ∧
      ∀i,dist z (x (reorder c i).val)=R (h i) := by
  classical
  obtain ⟨inside,outside⟩ := mem_sdiff.mp hz
  have mem (i : Fin 7) : x i.val∈physicalCore 7 x :=
    mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  have labels (i : Fin 7) := ctx.measured z inside _ (ctx.inSet (mem (reorder c i)))
    (fun eq => outside (eq ▸ mem (reorder c i)))
  choose h bound measured using labels
  refine ⟨h,bound,?_,measured⟩
  obtain ⟨y,cy,top⟩ := diameter_neighbour ctx.inSet ctx.maximal inside outside
  obtain ⟨j,small,rfl⟩ := mem_physicalCore.mp cy
  let i := reorder c ⟨j,small⟩
  have rev : reorder c i=⟨j,small⟩ := reorder_twice c _
  have equal := measured i
  rw [rev] at equal
  have topHue : R (h i)=R 4 := equal.symm.trans top
  apply Finset.mem_image.mpr
  refine ⟨i,mem_univ _,?_⟩
  rcases lt_or_eq_of_le (bound i) with lt|eq
  · exact False.elim ((ctx.top _ lt).ne topHue)
  · exact eq

theorem reject_observer (c : Kind) {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (model c) i j).val)^2)
    (z : Plane) (h : Fin 7→Nat) (hi : ∀i,h i≤4) (lo : ∀i,offset c≤h i)
    (used : 4∈Finset.univ.image h) (many : c=.hex ∨ 4≤(Finset.univ.image h).card)
    (measured : ∀i,dist z (x (reorder c i).val)=R (h i)) : False := by
  classical
  let t := rootParameter c R
  let s := (R 0)^2
  let X := (R 3)^2/s
  let Y := (R 4)^2/s
  obtain ⟨root,oldHue⟩ := old_scale c ctx table
  have width : radix c+offset c=5 := by cases c <;> rfl
  obtain ⟨bound,digits⟩ := encode_bounds c h (fun i=>⟨lo i,by rw [width]; have := hi i; omega⟩)
  have palette := hues_of_code c (encode c h) h digits
  have active : eligible c (encode c h)=true := by
    apply decide_eq_true
    change 4∈hues c (encode c h) ∧ (c=.hex ∨ 4≤(hues c (encode c h)).card)
    rw [palette]
    exact ⟨used,many⟩
  have pos : 0<s := ctx.square_positive 0
  have newPos : 0<(R 3)^2 := ctx.square_positive 3
  have topPos : 0<R 4 := (ctx.positive 0 (by decide)).trans (ctx.top 0 (by decide))
  have uniqX : (R 3)^2≠(R 0)^2 :=
    ctx.square_injective.ne (show (3 : Fin 4)≠0 by decide)
  have uniqY : (R 4)^2≠(R 0)^2 := by
    intro eq
    exact (ctx.top 0 (by decide)).ne ((sq_eq_sq₀ topPos.le (ctx.nonneg 0 (by decide))).mp eq).symm
  have xo : X≠ev t (old c 0) := by
    rw [oldHue 0]
    exact fun eq => uniqX ((div_left_inj' pos.ne').mp eq)
  have yo : Y≠ev t (old c 0) := by
    rw [oldHue 0]
    exact fun eq => uniqY ((div_left_inj' pos.ne').mp eq)
  apply no_star c (encode c h) t X Y s (fun i=>x (reorder c i).val) z root (irreducible c)
    bound active (div_ne_zero newPos.ne' pos.ne') (div_ne_zero (pow_ne_zero _ topPos.ne') pos.ne') xo yo
    (old_pairs c ctx table)
  intro i
  rw [sqDist,measured i]
  unfold value
  rw [digits i]
  have b := hi i
  have choice : h i=0 ∨ h i=1 ∨ h i=2 ∨ h i=3 ∨ h i=4 := by omega
  rcases choice with e|e|e|e|e
  · rw [e]
    simpa only [lconst] using oldHue 0
  · rw [e]
    simpa only [lconst] using oldHue 1
  · rw [e]
    simpa only [lconst] using oldHue 2
  · rw [e]
    exact lxval t X Y
  · rw [e]
    exact lyval t X Y

theorem hex_unit_partner {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (model .hex) i j).val)^2)
    (z : Plane) (hz : z∈A \ physicalCore 7 x) : ∃ i : Fin 7,dist z (x i.val)=R 0 := by
  classical
  obtain ⟨h,hi,used,measured⟩ := measure_observer .hex ctx z hz
  by_contra! miss
  apply reject_observer .hex ctx table z h hi _ used (Or.inl rfl) measured
  intro i
  change 1≤h i
  by_contra! small
  have eq : h i=0 := by omega
  exact miss (reorder .hex i) ((measured i).trans (congrArg R eq))

theorem hept_three {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (model .hept) i j).val)^2)
    (z : Plane) (hz : z∈A \ physicalCore 7 x) : ((physicalCore 7 x).image (dist z)).card≤3 := by
  classical
  obtain ⟨h,hi,used,measured⟩ := measure_observer .hept ctx z hz
  have small : (Finset.univ.image h).card≤3 := by
    by_contra! big
    exact reject_observer .hept ctx table z h hi (fun _=>Nat.zero_le _) used (Or.inr big) measured
  have sub : (physicalCore 7 x).image (dist z) ⊆ (Finset.univ.image h).image R := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨j,range,rfl⟩ := mem_physicalCore.mp hy
    let i : Fin 7 := ⟨j,range⟩
    refine mem_image.mpr ⟨h i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    exact (measured i).symm
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans small)

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.hex_unit_partner
#print axioms Erdos132.CappedStar.hept_three
