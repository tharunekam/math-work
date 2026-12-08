import PositiveOriginalTrilinearFrozenRectangle
import OriginalVectorChartSingleModel
import TruePhysicalChartPackage
import NestedOriginalPhysicalStep

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex E138Regularity.Higher
open scoped BigOperators

/-- An actual two-dimensional direction rectangle of prescribed comparable
side, with one nonzero original physical step. Its marked directions all
have many true heights and every vertical prefix lies in the correct Bohr
neighborhood for that direction's own genuine generator set. -/
structure FrozenOriginalDirectionRectangle {I : Type*} {p out : ℕ} [Fact p.Prime]
    (J : ℕ) (c : TruePhysicalChartPackage 1 p I out) (d hden : ℝ) where
  w : ℕ
  h : ℕ
  xshape : J≤w ∧ w<2*J
  yshape : J≤h ∧ h<2*J
  base : Fin 2 → ZMod p
  step : ZMod p
  nonzero : step≠0
  drift : 48*(step.val*J)≤p
  marks : Finset (Fin w × Fin h)
  mass : d*((w*h:ℕ):ℝ)≤marks.card
  actual : ∀ z ∈ marks,
    let x : Fin 2 → ZMod p := ![base 0+step*(z.1.val:ZMod p),base 1+step*(z.2.val:ZMod p)]
    x ∈ c.directions ∧ hden*(p:ℝ)≤(c.heights x).card ∧
      ∀ χ ∈ c.generators x, ∀ k : ℕ, k≤2*J → ‖χ (k • step)-1‖≤1

/-- The vector chart from the genuine U5 sparse generator extraction
freezes the entire original generator list on every retained direction
of one dense common-stride rectangle, with polynomial cost in J. -/
theorem freeze_actual_original_direction_chart {I : Type*} {p out J B : ℕ} [Fact p.Prime]
    (jp : 0<J) (c : TruePhysicalChartPackage 1 p I out) (M : Finset (Fin c.models.length))
    (H : Finset (Fin 2 → ZMod p)) (inside : H ⊆ c.directions) (hden : ℝ)
    (heights : ∀ h ∈ H, hden*(p:ℝ)≤(c.heights h).card)
    (cover : ∀ h ∈ H, ∀ χ ∈ c.generators h, ∃ j : M, χ=(c.models.get j.1).2 h)
    {η : ℝ} (ep : 0<η) (Γ : OriginalVectorPlanarChart p p B H
      (fun h (j : M) => AddChar.zmodAddEquiv.symm ((c.models.get j.1).2 h)) (η/48))
    (count : (Γ.J:ℝ)*η^3≤8192) (room : originalTrilinearParentWidth (Fintype.card M) J≤B) :
    Nonempty (FrozenOriginalDirectionRectangle J c ((η/48)*η^3/8192) hden) := by
  classical
  let m := Fintype.card M
  let idx := Fintype.equivFin M
  obtain ⟨l,S,_,mass,mode⟩ := original_vector_chart_single_model Γ (by positivity) ep count
  let A := fun j : Fin m => Γ.a l (idx.symm j)
  let B₁ := fun j : Fin m => Γ.b l (idx.symm j)
  let C := fun j : Fin m => Γ.c l (idx.symm j)
  let D := fun j : Fin m => Γ.e l (idx.symm j)
  have kl : originalTrilinearParentWidth m J≤Γ.K := room.trans Γ.width
  obtain ⟨t,tp,cap,R,flat⟩ := positive_original_trilinear_frozen_rectangle m J jp A B₁ C D Γ.q S
    (by positivity) mass (kl.trans Γ.xspan.1) (kl.trans Γ.yspan.1)
  let step := Γ.q*(t:ZMod p)
  let base : Fin 2 → ZMod p := ![Γ.base 0+Γ.q*(R.x₀:ZMod p),Γ.base 1+Γ.q*(R.y₀:ZMod p)]
  obtain ⟨nz,_,small⟩ := nested_original_physical_step (C:=48) Γ.q Γ.qne (by decide) tp jp
    (cap.trans kl) Γ.drift
  refine ⟨{
    w:=R.w,h:=R.h,xshape:=⟨R.wlo,R.whi⟩,yshape:=⟨R.hlo,R.hhi⟩
    base:=base,step:=step,nonzero:=nz,drift:=small,marks:=R.marks,mass:=R.mass,actual:=?_}⟩
  intro z hz site
  let parent : Fin 2 → ZMod p :=
    ![Γ.base 0+Γ.q*((R.x z.1).val:ZMod p),Γ.base 1+Γ.q*((R.y z.2).val:ZMod p)]
  have same : site=parent := by
    funext i
    apply (Fin.forall_fin_two.mpr ?_) i
    constructor
    · change (Γ.base 0+Γ.q*(R.x₀:ZMod p))+(Γ.q*(t:ZMod p))*(z.1.val:ZMod p)=_
      change _=Γ.base 0+Γ.q*((R.x z.1).val:ZMod p)
      rw [R.xval,Nat.cast_add,Nat.cast_mul]; ring
    · change (Γ.base 1+Γ.q*(R.y₀:ZMod p))+(Γ.q*(t:ZMod p))*(z.2.val:ZMod p)=_
      change _=Γ.base 1+Γ.q*((R.y z.2).val:ZMod p)
      rw [R.yval,Nat.cast_add,Nat.cast_mul]; ring
  rw [same]
  obtain ⟨mem,agree⟩ := mode (R.x z.1,R.y z.2) ((R.origin z).mp hz)
  refine ⟨inside mem,heights _ mem,?_⟩
  intro χ hc k hk
  obtain ⟨j,name⟩ := cover parent mem χ hc
  have tag : AddChar.zmodAddEquiv.symm χ=A (idx j)+((R.x z.1).val:ZMod p)*B₁ (idx j)+
      ((R.y z.2).val:ZMod p)*C (idx j)+(((R.x z.1).val:ZMod p)*((R.y z.2).val:ZMod p))*D (idx j) := by
    rw [name]
    simpa only [A,B₁,C,D,Equiv.symm_apply_apply] using agree j
  let coeff := AddChar.zmodAddEquiv.symm χ
  have normeq : ‖χ (k • step)-1‖=originalPhaseDisplacement ZMod.stdAddChar ((k:ZMod p)*((t:ZMod p)*Γ.q)*coeff) := by
    calc
      _ = ‖AddChar.zmodAddEquiv coeff (k • step)-1‖ := by rw [AddEquiv.apply_symm_apply]
      _ = _ := by
        rw [zmod_character_eq_standard]
        unfold originalPhaseDisplacement
        congr 2
        simp only [step,nsmul_eq_mul]
        ring
  rw [normeq]
  change originalPhaseDisplacement ZMod.stdAddChar ((k:ZMod p)*((t:ZMod p)*Γ.q)*AddChar.zmodAddEquiv.symm χ)≤1
  rw [tag]
  exact flat (idx j) z.1 z.2 k hk

end E138Regularity.PhysicalProbeSampling
