import UnitarySpecialization
import RotationRingRarity

namespace Erdos132.UnitaryCanonical

open DiameterArc OddPlaneTransport RotationDivisibility RotationRingRarity
open OMA.S_erdos_132 (rareDistances)

theorem normalized_unitary {A : Finset ℂ} {a b : ℂ} (ne : a≠b) {R : Subring ℂ}
    (rot : containsRotations A R) (h : R →+* ℂ)
    (unit : UnitaryCharacterGap.unitary A R rot h) :
    UnitaryCharacterGap.unitary (A.image (normalize a b)) R (normalized_rotations ne rot) h := by
  intro x hx y hy p hp t ht different same
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ht
  have pt : p≠t := fun e => different (congrArg _ e)
  have n : b-a≠0 := sub_ne_zero.mpr ne.symm
  have rn : ‖b-a‖≠0 := by simpa using n
  rw [length,length] at same
  have eq : dist x y=dist p t := by
    have scaled := congrArg (fun v : ℝ => v*‖b-a‖) same
    simpa only [div_mul_cancel₀ _ rn] using scaled
  have ratio : (normalize a b x-normalize a b y)/(normalize a b p-normalize a b t)=(x-y)/(p-t) := by
    rw [gap,gap]
    field_simp [n,sub_ne_zero.mpr pt]
  have sameElement : (⟨_,normalized_rotations ne rot _ (Finset.mem_image_of_mem _ hx)
      _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ ht)
      different (by rw [length,length,eq])⟩ : R) = ⟨_,rot _ hx _ hy _ hp _ ht pt eq⟩ := Subtype.ext ratio
  exact sameElement.symm ▸ unit _ hx _ hy _ hp _ ht pt eq

theorem complex {X : Type*} [TopologicalSpace X] (S : Set X) (pre : IsPreconnected S)
    (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R) (five : 5≤A.card)
    (H : X → R →+* ℂ) (cont : ∀ v : R, ContinuousOn (fun t => H t v) S)
    (unit : ∀ t ∈ S, UnitaryCharacterGap.unitary A R rot (H t))
    {start finish : X} (hs : start ∈ S) (hf : finish ∈ S)
    (base : ∀ v : R, H start v = (v:ℂ))
    (target : ∀ u v : R, u*v=1 → ‖H finish u‖=1) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
  have some : A.offDiag.Nonempty := ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,diff⟩⟩
  obtain ⟨⟨a,b⟩,pair,best⟩ := Finset.exists_max_image A.offDiag (fun p => dist p.1 p.2) some
  obtain ⟨aa,ba,ne⟩ := Finset.mem_offDiag.mp pair
  have nn : b-a≠0 := sub_ne_zero.mpr ne.symm
  have np : 0<‖b-a‖ := norm_pos_iff.mpr nn
  let B := A.image (normalize a b)
  have zero : (0:ℂ)∈B := Finset.mem_image.mpr ⟨a,aa,by simp [normalize]⟩
  have one : (1:ℂ)∈B := Finset.mem_image.mpr ⟨b,ba,by simp [normalize,nn]⟩
  have cap (v : ℂ) (hv : v∈B) (w : ℂ) (hw : w∈B) : dist v w≤1 := by
    obtain ⟨i,ia,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,ja,rfl⟩ := Finset.mem_image.mp hw
    by_cases eq : i=j
    · simp [eq]
    · rw [length,div_le_one np]
      have g := best (i,j) (Finset.mem_offDiag.mpr ⟨ia,ja,eq⟩)
      change dist i j≤dist a b at g
      calc
        dist i j≤dist a b := g
        _ = ‖b-a‖ := (dist_comm a b).trans (dist_eq_norm b a)
  have count : B.card=A.card := Finset.card_image_of_injective _ (injective ne)
  have result := UnitarySpecialization.connected_two S pre B R (normalized_rotations ne rot)
    zero one cap (by omega) H cont (fun t ht => normalized_unitary ne rot (H t) (unit t ht))
    hs hf base target
  exact result.trans (RotationRingRarity.transfer A ne)

theorem canonical {X : Type*} [TopologicalSpace X] (T : Set X) (pre : IsPreconnected T)
    (S : Finset Plane) (R : Subring ℂ) (rot : containsRotations (complexSites S) R)
    (five : 5≤S.card) (H : X → R →+* ℂ)
    (cont : ∀ v : R, ContinuousOn (fun t => H t v) T)
    (unit : ∀ t ∈ T, UnitaryCharacterGap.unitary (complexSites S) R rot (H t))
    {start finish : X} (hs : start ∈ T) (hf : finish ∈ T)
    (base : ∀ v : R, H start v = (v:ℂ))
    (target : ∀ u v : R, u*v=1 → ‖H finish u‖=1) :
    2 ≤ (rareDistances S).card := by
  have count := model_count (complexSites S)
  rw [model_inverse] at count
  simpa only [model_inverse] using complex T pre (complexSites S) R rot (by omega)
    H cont unit hs hf base target

#print axioms normalized_unitary
#print axioms complex
#print axioms canonical

end Erdos132.UnitaryCanonical
