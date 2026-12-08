import DiameterObserverFootprint
import NearPerfectComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.DiameterObserverReflection (squaredSpectrum diameter_free_regular_center)
open scoped Classical

/-- Squared distances in a similar complex chart and ordinary physical
distances have the same number of distinct values. -/
theorem similarity_spectrum_card (S : Finset Plane) (f : Plane ↪ ℂ) (r : ℝ) (pos : 0<r)
    (scale : ∀x y,dist (f x) (f y)=r*dist x y) :
    (squaredSpectrum (S.map f)).card=(spectrum S).card := by
  classical
  symm
  apply Finset.card_bij (fun d _ => (r*d)^2)
  · intro d hd
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨xs,ys,ne⟩ := Finset.mem_offDiag.mp h
    exact Finset.mem_image.mpr ⟨(f x,f y), Finset.mem_offDiag.mpr
      ⟨Finset.mem_map.mpr ⟨x,xs,rfl⟩,Finset.mem_map.mpr ⟨y,ys,rfl⟩,f.injective.ne ne⟩,
      congrArg (fun d:ℝ=>d^2) (scale x y)⟩
  · intro d hd e he eq
    obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp he
    have a := congrArg Real.sqrt eq
    simp only [Real.sqrt_sq (mul_nonneg pos.le (dist_nonneg : 0≤dist x y)),
      Real.sqrt_sq (mul_nonneg pos.le (dist_nonneg : 0≤dist u v))] at a
    exact mul_left_cancel₀ pos.ne' a
  · intro z hz
    obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp h
    obtain ⟨x,xs,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,ys,rfl⟩ := Finset.mem_map.mp hb
    exact ⟨dist x y, Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_offDiag.mpr ⟨xs,ys,fun e=>ne (congrArg f e)⟩,rfl⟩,
      (congrArg (fun d:ℝ=>d^2) (scale x y)).symm⟩

/-- Transfer the normalized observer theorem through a physical similarity,
retaining the original Euclidean diameter and its original ordinary palette. -/
theorem similarity_diameter_free_center (m n : ℕ) (many : 6≤m)
    (S T : Finset Plane) (sub : T⊆S) (size : T.card=2*m)
    (f : Plane ↪ ℂ) (r : ℝ) (pos : 0<r) (scale : ∀x y, dist (f x) (f y)=r*dist x y)
    (shape : (n=2*m ∧ ∀z:ℂ, z∈T.map f ↔ z^n=1) ∨
      (n=2*m+1 ∧ ∀z:ℂ, z∈T.map f ↔ z^n=1 ∧ z≠1))
    (circle : ∀x∈T, ‖f x‖=1) (O : Plane) (center : f O=0)
    (palette : (spectrum S).card=m+1) (D : ℝ)
    (upper : ∀x∈S,∀y∈S,dist x y≤D) (attained : ∃x∈T, ∃y∈T,dist x y=D)
    (w : Plane) (ws : w∈S) (out : w∉T) (absent : ∀z∈T,dist z w≠D) : w=O := by
  classical
  obtain ⟨a,atSite,b,bt,ab⟩ := attained
  have nonnegative : 0≤D := ab ▸ dist_nonneg
  have inside : T.map f⊆S.map f := by
    intro z hz
    obtain ⟨x,xt,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨x,sub xt,rfl⟩
  have charted : f w=0 := by
    apply diameter_free_regular_center m n many (S.map f) (T.map f) inside
      (by simpa only [Finset.card_map] using size) shape
      (fun z hz=>by obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz; exact circle x hx)
      ((similarity_spectrum_card S f r pos scale).trans palette) ((r*D)^2)
    · intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hy
      rw [scale]
      exact pow_le_pow_left₀ (mul_nonneg pos.le dist_nonneg) (mul_le_mul_of_nonneg_left (upper p hp q hq) pos.le) 2
    · exact ⟨f a,Finset.mem_map.mpr ⟨a,atSite,rfl⟩,f b,Finset.mem_map.mpr ⟨b,bt,rfl⟩,
        by rw [scale,ab]⟩
    · exact Finset.mem_map.mpr ⟨w,ws,rfl⟩
    · intro hw
      obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp hw
      exact out (f.injective eq ▸ hx)
    · intro z hz eq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      rw [scale] at eq
      have a := congrArg Real.sqrt eq
      rw [Real.sqrt_sq (mul_nonneg pos.le dist_nonneg),Real.sqrt_sq (mul_nonneg pos.le nonnegative)] at a
      exact absent x hx (mul_left_cancel₀ pos.ne' a)
  exact f.injective (charted.trans center.symm)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.similarity_spectrum_card
#print axioms Erdos132.NearPerfectMatching.similarity_diameter_free_center
