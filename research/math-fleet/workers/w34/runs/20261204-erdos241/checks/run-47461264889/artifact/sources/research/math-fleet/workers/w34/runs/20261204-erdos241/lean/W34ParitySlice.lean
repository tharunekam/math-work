import W34ParitySection
import W34SidonDerivative

/-! # A single parity slice forces a large two-torsion subgroup -/

open scoped BigOperators

namespace W34ParitySlice

open W34GroupSigned W34TwoLabelConstraint W34QuotientCentroid W34ParitySection

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem cancel_centroid {m b : ℕ} (hm : m=2*b)
    (hM : (Fintype.card C:ℤ)=(m:ℤ)^2-(m:ℤ)+2)
    {z : C} (hz : (2*(m:ℤ)-2) • z=0) : (2:ℕ) • z=0 := by
  have hc : (Fintype.card C:ℤ) • z=0 := by simpa using card_nsmul_eq_zero (x:=z)
  have h4 : (4:ℤ) • z=0 := by
    have he : (4:ℤ)=2*(Fintype.card C:ℤ)-(m:ℤ)*(2*(m:ℤ)-2) := by nlinarith only [hM]
    rw [he,sub_zsmul,mul_zsmul,mul_zsmul,hc,hz]
    simp
  have h2 : (2:ℤ) • z=0 := by
    have he : (2:ℤ)=(1-(b:ℤ))*4+(2*(m:ℤ)-2) := by rw [hm]; push_cast; ring
    rw [he,add_zsmul,mul_zsmul,h4,hz]
    simp
  exact_mod_cast h2

theorem card_base_le_two_torsion (l : C →+ ZMod 2) (x y : B → C)
    (hxy : ∀ i, l (x i)≠l (y i)) (hB3 : IsB3 (twoLabels x y))
    (hS : signedSupport (twoLabels x y)=Finset.univ)
    (hd : Function.Surjective (fun i : B => i+i))
    (hm : (twoLabels x y).card=2*Fintype.card B)
    (hM : (Fintype.card C:ℤ)=((twoLabels x y).card:ℤ)^2-((twoLabels x y).card:ℤ)+2)
    {t : B} (ht : t≠0) : Fintype.card B ≤ Nat.card (W34HallProduct.torsion C 2) := by
  classical
  let A := twoLabels x y
  let f : B → C := fun i => pick l x y (i,0)
  let D := B × ZMod 2
  let u := sectionMap l x y
  have ha := image_section l x y hxy
  have hs := left_inverse l x y hxy
  have hf (i : B) : (i,f i) ∈ A := by
    change u (i,0) ∈ twoLabels x y
    rw [ha]
    exact Finset.mem_image_of_mem u (Finset.mem_univ _)
  apply W34SidonDerivative.card_le_torsion hB3 f hf _ ht
  intro i
  obtain ⟨a,ha'⟩ := hd i
  change a+a=i at ha'
  let d : D := (a,0)
  have hd' : ((0:D)+d+d)=(i,0) := by
    apply Prod.ext
    · change (0:B)+a+a=i
      simpa using ha'
    · change (0:ZMod 2)+0+0=0
      simp
  have hw : (∑ g : B × C, fiberWeight (π l) (AddMonoidHom.snd B C) ((0:D)+d+d) g) =
      ∑ g : B × C, fiberWeight (π l) (AddMonoidHom.snd B C) (0:D) g := by
    rw [hd']
    exact (sum_fiber l i 0).trans (sum_fiber l 0 0).symm
  have e := equal_scaled_coordinates hB3 hS (π l) (AddMonoidHom.snd B C) u hs ha (0:D) d hw
  rw [hd'] at e
  change (2*(A.card:ℤ)-2) • f i = (2*(A.card:ℤ)-2) • f 0 at e
  have ez : (2*(A.card:ℤ)-2) • (f i-f 0)=0 := by rw [smul_sub,e,sub_self]
  have hz := cancel_centroid hm hM ez
  rwa [smul_sub,sub_eq_zero] at hz

end W34ParitySlice
