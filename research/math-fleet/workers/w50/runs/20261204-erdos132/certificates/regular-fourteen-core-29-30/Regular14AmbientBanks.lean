import CyclotomicTripling
import AmbientTrace

namespace Erdos132.AmbientTripledBanks

open TraceInterpolation CyclotomicPowerWitness AmbientTrace
open scoped Classical

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

def Third (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (x : F) : Prop :=
  ∃h : x∈K,σ ⟨x,h⟩=(⟨x,h⟩:K)^3-3*(⟨x,h⟩:K)

theorem affine (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (S : Finset F)
    {a b : F} (an : a≠0) (bn : b≠0) (record : ∀x∈S,Third K σ x ∧ Third K σ (a*x+b)) : S.card≤3 := by
  classical
  by_cases few : S.card≤1
  · omega
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  obtain ⟨⟨kx,_⟩,⟨ku,_⟩⟩ := record x hx
  obtain ⟨⟨ky,_⟩,⟨kv,_⟩⟩ := record y hy
  obtain ⟨ka,kb⟩ := affine_coefficients K kx ky xy ku kv
  let A : K := ⟨a,ka⟩
  let B : K := ⟨b,kb⟩
  let lift (v : {z // z∈S}) : K := ⟨v.1,(record v.1 v.2).1.choose⟩
  let T := S.attach.image lift
  have inj : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
  have size : T.card=S.card := by
    change (S.attach.image lift).card=_
    rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
  rw [←size]
  apply three_affine_matches σ (a:=A) (b:=B) (fun h => an (congrArg Subtype.val h))
    (fun h => bn (congrArg Subtype.val h)) T
  intro z hz
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨_,point⟩,⟨_,out⟩⟩ := record v.1 v.2
  exact ⟨point,out⟩

/-- Distinct intercepts suffice for arbitrary nonzero ambient slopes. The
intersection may compare two different subsets of the same root group. -/
theorem intersection (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (U V : Finset F)
    (u : ∀x∈U,Third K σ x) (v : ∀x∈V,Third K σ x) {a b c d : F}
    (bn : b≠0) (dn : d≠0) (ac : a≠c) :
    (bank U a b∩bank V c d).card≤3 := by
  classical
  let P := bank U a b∩bank V c d
  let point := fun x : F => (x-a)/b
  let S := P.image point
  have inj : Function.Injective point := by
    intro x y e
    have same := congrArg (fun z : F => z*b) e
    change ((x-a)/b)*b=((y-a)/b)*b at same
    rw [div_mul_cancel₀ _ bn,div_mul_cancel₀ _ bn] at same
    linear_combination same
  have size : S.card=P.card := Finset.card_image_of_injective _ inj
  change P.card≤3
  rw [←size]
  apply affine K σ S (a:=b/d) (b:=(a-c)/d) (div_ne_zero bn dn) (div_ne_zero (sub_ne_zero.mpr ac) dn)
  intro x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lu,lv⟩ := Finset.mem_inter.mp ht
  obtain ⟨h,hh,he⟩ := Finset.mem_image.mp lu
  obtain ⟨k,hk,ke⟩ := Finset.mem_image.mp lv
  have value : point t=h := by dsimp [point];rw [←he];field_simp [bn] <;> ring
  rw [value]
  have image : b/d*h+(a-c)/d=k := by
    have eq : a+b*h=c+d*k := he.trans ke.symm
    field_simp [dn]
    linear_combination eq
  exact ⟨u h hh,image.symm ▸ v k hk⟩

theorem physical28 {ζ : ℂ} (root : IsPrimitiveRoot ζ 28) (U V : Finset ℂ)
    (u : ∀x∈U,∃s : ℂ,s^28=1 ∧ x=s+s⁻¹) (v : ∀x∈V,∃s : ℂ,s^28=1 ∧ x=s+s⁻¹)
    {a b c d : ℂ} (bn : b≠0) (dn : d≠0) (ac : a≠c) :
    (bank U a b∩bank V c d).card≤3 := by
  let K := (circleField ζ).toSubfield
  obtain ⟨σ,rule⟩ := physical_power root (e:=3) (by decide)
  have valid {x : ℂ} (tr : ∃s : ℂ,s^28=1 ∧ x=s+s⁻¹) : Third K σ x := by
    obtain ⟨s,hs,rfl⟩ := tr
    have h := root_mem root hs
    refine ⟨K.add_mem h (K.inv_mem h),?_⟩
    exact tripled_trace σ rule (x:=⟨s,h⟩) (Subtype.ext hs)
  exact intersection K σ U V (fun x hx => valid (u x hx)) (fun x hx => valid (v x hx)) bn dn ac

#print axioms affine
#print axioms intersection
#print axioms physical28

end Erdos132.AmbientTripledBanks
