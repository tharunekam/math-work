import SignedMonotone
import ConjugationField

namespace Erdos132.RealShape

open Erdos132.CollinearRare Erdos132.SignedArea Erdos132.SignedCoordinates Finset
open Erdos132.RotationDirections Erdos132.ShapeField
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

private noncomputable def value (K : Subfield ℂ) (σ : K →+* ℝ) (z : ℂ) : ℝ :=
  if hz : z ∈ K then σ ⟨z,hz⟩ else 0

private theorem value_inj (K : Subfield ℂ) (σ : K →+* ℝ) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K)
    (same : value K σ a = value K σ b) : a = b := by
  have eq : σ ⟨a,ha⟩ = σ ⟨b,hb⟩ := by simpa only [value,dif_pos ha,dif_pos hb] using same
  exact congrArg Subtype.val (σ.injective eq)

private theorem value_sub (K : Subfield ℂ) (σ : K →+* ℝ) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    value K σ (a-b) = value K σ a - value K σ b := by
  simp only [value,dif_pos ha,dif_pos hb,dif_pos (K.sub_mem ha hb)]
  exact map_sub σ ⟨a,ha⟩ ⟨b,hb⟩

private theorem value_mul (K : Subfield ℂ) (σ : K →+* ℝ) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    value K σ (a*b) = value K σ a * value K σ b := by
  simp only [value,dif_pos ha,dif_pos hb,dif_pos (K.mul_mem ha hb)]
  exact map_mul σ ⟨a,ha⟩ ⟨b,hb⟩

private theorem stable_case (A : Finset Plane) (size : 3 ≤ A.card)
    (σ : shapeField A →+* ℝ) (stable : ∀ z ∈ shapeField A, conj z ∈ shapeField A) :
    2 ≤ (rareDistances A).card := by
  classical
  let K := shapeField A
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (show 1 < A.card by omega)
  let b := coord q - coord p
  have nz : b ≠ 0 := sub_ne_zero.mpr (fun h => hn (coord_injective h).symm)
  let g (x : Plane) := (coord x - coord p)/b
  have lands (x : Plane) (hx : x ∈ A) : g x ∈ K := by
    by_cases h : x = p
    · simpa only [g,h,sub_self,zero_div] using K.zero_mem
    · apply Subfield.subset_closure
      exact ⟨(x,p),mem_offDiag.mpr ⟨hx,hp,h⟩,(q,p),mem_offDiag.mpr ⟨hq,hp,hn.symm⟩,rfl⟩
  have inj : Function.Injective g := by
    intro x y eq
    have same : coord x-coord p = coord y-coord p := (div_left_inj' nz).mp eq
    exact coord_injective (sub_left_inj.mp same)
  let u := fun x => value K σ (g x)
  let v := fun x => value K σ (conj (g x))
  have uinj : Set.InjOn u ↑A := by
    intro x hx y hy eq
    exact inj (value_inj K σ (lands x hx) (lands y hy) eq)
  have vinj : Set.InjOn v ↑A := by
    intro x hx y hy eq
    have h := value_inj K σ (stable _ (lands x hx)) (stable _ (lands y hy)) eq
    exact inj ((starRingEnd ℂ).injective h)
  let f := fun d : ℝ => value K σ ((d^2 / Complex.normSq b : ℝ) : ℂ)
  let M : Model A := {
    u := u
    v := v
    value := f
    injective_u := uinj
    represents := by
      intro x hx y hy _
      have hx' := lands x hx
      have hy' := lands y hy
      have gx : g y - g x = (coord y-coord x)/b := by dsimp [g]; ring
      change (value K σ (g y) - value K σ (g x)) *
        (value K σ (conj (g y)) - value K σ (conj (g x))) = _
      rw [←value_sub K σ hy' hx',←value_sub K σ (stable _ hy') (stable _ hx')]
      rw [←value_mul K σ (K.sub_mem hy' hx') (K.sub_mem (stable _ hy') (stable _ hx'))]
      rw [←map_sub,Complex.mul_conj,gx,Complex.normSq_div,Erdos132.ConjugationField.normSq_displacement]
      change value K σ (((dist y x)^2 / Complex.normSq b : ℝ) : ℂ) = _
      rw [dist_comm y x] }
  apply Erdos132.SignedMonotone.two_rare M size
  intro d hd
  obtain ⟨⟨x,y⟩,hxy,hd⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  change dist x y = d at hd
  rw [←hd,←M.represents _ hx _ hy ne]
  change (u y-u x)*(v y-v x) ≠ 0
  exact mul_ne_zero (sub_ne_zero.mpr (fun h => ne (uinj hy hx h).symm))
    (sub_ne_zero.mpr (fun h => ne (vinj hy hx h).symm))

/-- Any real field embedding of the intrinsic complex shape field gives
two distinct canonical rare lengths for every configuration of size ≥3.
No preservation of complex conjugation by the real embedding is assumed. -/
theorem two_rare_of_real_embedding (A : Finset Plane) (size : 3 ≤ A.card)
    (σ : shapeField A →+* ℝ) : 2 ≤ (rareDistances A).card := by
  classical
  rcases field_or_rare_square A with same | bound
  · apply stable_case A size σ
    intro z hz
    rw [←same] at hz ⊢
    exact Erdos132.ConjugationField.rotation_closed_conjugation A hz
  · by_contra! h
    have zero : (rareDistances A).card - 1 = 0 := by omega
    rw [zero] at bound
    exact (by decide : ¬ (3 : ℕ) ≤ 0^2) (size.trans bound)

end Erdos132.RealShape

#print axioms Erdos132.RealShape.two_rare_of_real_embedding
