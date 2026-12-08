import PhysicalConicCoordinateCore
import OriginalSevenConicParameter
import RealRootCoverPolynomial
import EquilateralFrameMetric

namespace Erdos132.ConicFrame
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.ConicGram (Family Linear originalSite originalHue line ratio denominator gradient chartU chartV linearValue PhysicalParameter)
open Erdos132.RealRootCover (val val_add val_scale val_agree Coeffs)
open Erdos132.ReflectedPattern (digit)

private theorem val_sub (t : ℝ) (p q : Coeffs) :
    val t (RealRootCover.sub p q)=val t p-val t q := by
  simp [RealRootCover.sub,val_add,val_scale]
  <;> ring

private theorem val_denom (F : Family) (t : ℝ) : val t (denom F)=denominator F t := by
  simp [denom,val,denominator]
  <;> ring

private theorem val_coeff (F : Family) (l : Linear) (t : ℝ) (d : denominator F t≠0) :
    val t (coeff F l)=denominator F t*linearValue l (chartU F t) (chartV F t) := by
  unfold coeff numU numV
  simp only [val_add,val_sub,val_scale,val_denom,val]
  unfold chartU chartV gradient linearValue
  field_simp [d]
  <;> ring

/-- One rational parameter supplies all five physical squared hues and the
coordinates of all seven *originally indexed* pins. Arbitrary further sites
share the same positive scale and metric. -/
def Modeled (F : Family) (C : Diagram) : Prop :=
  ∀ (p : Nat → Plane) (r : Nat → ℝ),
    (∀ k,k<5 → 0<r k) → (∀ k l,k<5 → l<5 → k≠l → r k≠r l) →
    (∀ i j,i<7 → j<7 → i≠j → sqDist (p i) (p j)=r (digit 7 F.sourceWord i j)) →
    ∃ (t s : ℝ) (U V : Nat → ℝ), 0<s ∧ s=r (originalHue F 0) ∧ val t C.common≠0 ∧
      (∀ k,k<5 → val t (hue C k)=val t C.common*(r k/s)) ∧
      (∀ i,i<7 → val t (xrow C i)=3*val t C.common*U i ∧
                 val t (yrow C i)=3*val t C.common*V i) ∧
      (∀ i j,(U i-U j)^2+(U i-U j)*(V i-V j)+(V i-V j)^2=sqDist (p i) (p j)/s)

theorem physical_coordinates (F : Family) (C : Diagram) (packet : ready F C)
    (parameter : PhysicalParameter F) : Modeled F C := by
  intro p r pos distinct edges
  obtain ⟨spos,baseBound,common,anchorBound,anchors,palette,edgeBound,coords⟩:=packet
  obtain ⟨t,den,_,_,aff,_⟩:=parameter p r pos distinct edges
  let s:=r (originalHue F 0)
  have sp : 0<s:=pos _ baseBound
  have nz : s≠0:=ne_of_gt sp
  have sv : (F.scale:ℝ)≠0 := by exact_mod_cast (ne_of_gt spos)
  have qc : val t C.common=F.scale*denominator F t := by
    simpa only [val_scale,val_denom] using val_agree t _ _ common
  have qn : val t C.common≠0 := by
    rw [qc]
    exact mul_ne_zero sv den
  have hrow (k : Nat) (hk : k<5) : val t (hue C k)=val t C.common*(r k/s) := by
    obtain ⟨klt,orig,agr⟩:=palette ⟨k,hk⟩
    have row:=aff (invHue C k) klt
    have scaled : ratio F r (invHue C k)=r k/s := by
      simp only [ratio,orig,s,div_eq_mul_inv,mul_comm]
    rw [scaled] at row
    have hv:=val_agree t _ _ agr
    change val t (hue C k)=val t (coeff F (line F (invHue C k))) at hv
    rw [val_coeff F _ t den,←row] at hv
    rw [hv,qc]
    ring
  have erow (i j : Nat) (hi : i<7) (hj : j<7) :
      val t (edge F C i j)=val t C.common*EquilateralFrame.normalized p s i j := by
    by_cases same : i=j
    · subst j
      simp [edge,val,EquilateralFrame.normalized,sqDist_coords]
    · have bound:=edgeBound ⟨i,hi⟩ ⟨j,hj⟩ (fun eq=>same (congrArg Fin.val eq))
      simp only [edge,if_neg same,EquilateralFrame.normalized,edges i j hi hj same]
      exact hrow _ bound
  have trip (a b : Fin 3) (ne : a≠b) : sqDist (p (originalSite F a)) (p (originalSite F b))=s := by
    obtain ⟨diff,label⟩:=anchors a b ne
    rw [edges _ _ (anchorBound a) (anchorBound b) diff,label]
  let o:=originalSite F 0
  let e:=originalSite F 1
  let c:=originalSite F 2
  let U:=EquilateralFrame.u p s o e c
  let V:=EquilateralFrame.v p s o e c
  have hr (h : Fin 3) (i : Fin 7) :
      val t (horiz F C h i)=val t C.common*EquilateralFrame.horizontal p s o (originalSite F h) i := by
    unfold horiz EquilateralFrame.horizontal
    rw [val_sub,val_add,erow _ _ (anchorBound (0:Fin 3)) i.isLt,erow _ _ (anchorBound h) i.isLt]
    dsimp [o]
    ring
  refine ⟨t,s,U,V,sp,rfl,qn,hrow,?_,?_⟩
  · intro i hi
    let a : Fin 7:=⟨i,hi⟩
    obtain ⟨ex,ey⟩:=coords a
    have hx:=val_agree t _ _ ex
    have hy:=val_agree t _ _ ey
    rw [val_sub,val_scale,hr (1:Fin 3) a,hr (2:Fin 3) a] at hx
    rw [val_sub,val_scale,hr (2:Fin 3) a,hr (1:Fin 3) a] at hy
    constructor
    · change val t (xrow C a)=3*val t C.common*EquilateralFrame.u p s o e c a
      unfold EquilateralFrame.u
      dsimp only [e,c]
      linear_combination hx
    · change val t (yrow C a)=3*val t C.common*EquilateralFrame.v p s o e c a
      unfold EquilateralFrame.v
      dsimp only [e,c]
      linear_combination hy
  · intro i j
    exact EquilateralFrame.metric p s o e c nz (trip 0 1 (by decide))
      (trip 0 2 (by decide)) (trip 1 2 (by decide)) i j

end Erdos132.ConicFrame
#print axioms Erdos132.ConicFrame.physical_coordinates
