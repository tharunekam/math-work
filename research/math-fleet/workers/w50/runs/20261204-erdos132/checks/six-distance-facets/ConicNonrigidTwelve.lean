import ConicGenericFourForceParameter
import ConicSignedExceptionalOriginalTwelve

namespace Erdos132.ConicTwelve
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit)
open Erdos132.ConicGram (Family)
open Erdos132.ConicFrame (Diagram xrow yrow)
open Erdos132.ConicSpokes (normForm PhysicalObservers)
open Erdos132.RealRootCover (val)
open Erdos132.ConicForest (CoversBank badList wordKey)
open Erdos132.ConicGeneric (Group Routed Measures checked dispatch entryOK radius)
open Erdos132.ConicParameterCover (Packet certified)
open Erdos132.ObserverPatterns (NoCappedTwelve vertices pairs arrangementLabels)

def OldAttained (F : Family) : Prop :=
  ∀ h : Fin 5,∃ i j : Fin 7,i≠j ∧ digit 7 F.sourceWord i j=h.val

instance (F : Family) : Decidable (OldAttained F) := by unfold OldAttained; infer_instance

private theorem unscale_metric (q x y u v r : ℝ) (den : q≠0)
    (norm : normForm (x-u) (y-v)=9*q^2*r) :
    (x/(3*q)-u/(3*q))^2+(x/(3*q)-u/(3*q))*(y/(3*q)-v/(3*q))+(y/(3*q)-v/(3*q))^2=r := by
  unfold normForm at norm
  field_simp [den]
  linear_combination norm

/-- Generic Cramer specialization and the entire exceptional catalogue apply
to one and the same original physical frame, observer radii and 66-edge cap. -/
theorem original_nonrigid_twelve (F : Family) (C : Diagram) (parts : List Packet) (G : Group)
    (ws : List ConicReduction.Reduction) (records : List Routed) (geometry : PhysicalObservers F C)
    (attains : OldAttained F) (table : checked C (badList C++parts.map Packet.p) G)
    (routed : dispatch (badList C++parts.map Packet.p) G.sites ws records=true)
    (valid : G.sites.all (entryOK C)=true) (covered : CoversBank F C (records.map Prod.fst))
    (exceptions : ∀ g∈parts,certified g=true ∧ ∃ models : List ConicFiber.Model,
      ConicFiber.complete g models=true ∧ (∀ m∈models,ConicFiber.signedPins C m.fiber=true) ∧
      ∀ m∈models,NoCappedTwelve ⟨F.sourceWord,m.fiber.centers⟩)
    (sites : Nat → Plane) (r : Nat → ℝ) (s : Fin 5 → Nat → Nat) (m : Fin 5 → Fin 5 → Nat)
    (positive : ∀ c,c<6 → 0<r c) (distinct : ∀ c d,c<6 → d<6 → c≠d → r c≠r d)
    (core : ∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 F.sourceWord i j))
    (small : ∀ a i,i<7 → s a i<6)
    (seen : ∀ a i,i<7 → sqDist (sites (7+a.val)) (sites i)=r (s a i))
    (symm : ∀ a b,m a b=m b a)
    (edge : ∀ a b,a≠b → m a b<6 ∧ sqDist (sites (7+a.val)) (sites (7+b.val))=r (m a b))
    (maximum : ∀ i j,i<12 → j<12 → sqDist (sites i) (sites j)≤r 5)
    (attained : ∃ i j,i<12 ∧ j<12 ∧ sqDist (sites i) (sites j)=r 5)
    (cap : ∀ c,c<6 → (pairs.map (fun e=>digit 7 F.sourceWord e.1 e.2) ++
      arrangementLabels (fun i=>vertices.map (s i)) m (List.finRange 5) []).count c≤15) : False := by
  have lower (k : Nat) (hk : k<5) : r k≤r 5 := by
    obtain ⟨i,j,ne,eq⟩:=attains ⟨k,hk⟩
    have h:=core i j i.isLt j.isLt (fun same=>ne (Fin.ext same))
    rw [eq] at h
    rw [←h]
    exact maximum i j (by have hi:=i.isLt; omega) (by have hj:=j.isLt; omega)
  obtain ⟨t,B,z,X,Y,posB,_,_,palette,hues,pins,metric,observers⟩:=geometry sites r positive distinct lower core
  -- The scalar equating z to the sixth physical radius is retained by the observer predicate.
  let cast4 (a : Fin 4) : Fin 5:=⟨a.val,by have h:=a.isLt; omega⟩
  let newIndex (a : Fin 4):=7+(cast4 a).val
  let labels (a : Fin 4):=s (cast4 a)
  have qn:=palette.1
  obtain ⟨sixth,gt,apart,measures⟩:=ConicGeneric.physical_measures C sites r X Y t B posB qn
    (positive 5 (by decide)) (fun h hh=>distinct 5 h (by decide) (by omega) (by omega)) hues pins metric
  have sep (a b : Fin 4) (xx : X (newIndex a)=X (newIndex b)) (yy : Y (newIndex a)=Y (newIndex b)) : a=b := by
    by_contra ne
    have ne' : cast4 a≠cast4 b:=fun h=>ne (Fin.ext (congrArg Fin.val h))
    obtain ⟨bound,me⟩:=edge (cast4 a) (cast4 b) ne'
    have h:=metric (newIndex a) (newIndex b)
    change sqDist (sites (newIndex a)) (sites (newIndex b))=r _ at me
    rw [xx,yy,me] at h
    simp only [sub_self,normForm,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h
    exact (ne_of_gt (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero qn))
      (div_pos (positive _ bound) posB))) h.symm
  obtain ⟨g,member,root⟩:=ConicGeneric.four_force_parameter F C parts G ws records t z sixth
    (X ∘ newIndex) (Y ∘ newIndex) labels table routed valid covered palette gt apart
    (fun a=>small (cast4 a)) (fun a=>measures _ _ (small (cast4 a)) (seen (cast4 a)))
    (fun a=>observers _ _ (small (cast4 a)) (seen (cast4 a))) sep
  obtain ⟨cover,models,alignment,signs,closed⟩:=exceptions g member
  let q:=val t C.common
  apply signed_exceptional_original_twelve F C g models cover alignment signs closed sites r s m t B
    (fun i=>X i/(3*q)) (fun i=>Y i/(3*q)) posB qn root _ _ positive core small seen symm edge maximum attained cap
  · intro i hi
    obtain ⟨px,py⟩:=pins i hi
    rw [px,py]
    have nz : 3*q≠0:=mul_ne_zero (by norm_num) qn
    constructor <;> field_simp [nz]
  · intro i j
    exact unscale_metric q _ _ _ _ _ qn (metric i j)

end Erdos132.ConicTwelve
#print axioms Erdos132.ConicTwelve.original_nonrigid_twelve
