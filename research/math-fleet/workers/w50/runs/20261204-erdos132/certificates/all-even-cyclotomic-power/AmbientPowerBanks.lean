import CyclotomicPowerBounds
import AmbientTrace

namespace Erdos132.AmbientPowerBanks

open TraceInterpolation CyclotomicPowerWitness AmbientTrace
open scoped Classical

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

def Powered (e : ℕ) (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (x : F) : Prop :=
  ∃h : x∈K,σ ⟨x,h⟩=CyclotomicTraceRecurrence.traceValue (⟨x,h⟩:K) e

theorem affine {e : ℕ} (en : 2≤e) (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (S : Finset F)
    {a b : F} (an : a≠0) (bn : b≠0) (record : ∀x∈S,Powered e K σ x ∧ Powered e K σ (a*x+b)) : S.card≤e := by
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
  apply CyclotomicPowerBounds.affine en σ (a:=B) (b:=A) (fun h => bn (congrArg Subtype.val h))
    (fun h => an (congrArg Subtype.val h)) T
  intro z hz
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨_,point⟩,⟨_,out⟩⟩ := record v.1 v.2
  have o : σ (A*(lift v)+B)=CyclotomicTraceRecurrence.traceValue (A*(lift v)+B) e := out
  exact ⟨point,by simpa only [add_comm B (A*lift v)] using o⟩

/-- Distinct intercepts suffice for arbitrary nonzero ambient slopes. The
intersection may compare two different subsets of the same root group. -/
theorem intersection {e : ℕ} (en : 2≤e) (K : Subfield F) [Algebra ℚ K] (σ : K≃ₐ[ℚ]K) (U V : Finset F)
    (u : ∀x∈U,Powered e K σ x) (v : ∀x∈V,Powered e K σ x) {a b c d : F}
    (bn : b≠0) (dn : d≠0) (ac : a≠c) :
    (bank U a b∩bank V c d).card≤e := by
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
  change P.card≤e
  rw [←size]
  apply affine en K σ S (a:=b/d) (b:=(a-c)/d) (div_ne_zero bn dn) (div_ne_zero (sub_ne_zero.mpr ac) dn)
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

theorem physical {ζ : ℂ} {n e : ℕ} [NeZero n] (root : IsPrimitiveRoot ζ n) (en : 2≤e) (cop : e.Coprime n) (U V : Finset ℂ)
    (u : ∀x∈U,∃s : ℂ,s^n=1 ∧ x=s+s⁻¹) (v : ∀x∈V,∃s : ℂ,s^n=1 ∧ x=s+s⁻¹)
    {a b c d : ℂ} (bn : b≠0) (dn : d≠0) (ac : a≠c) :
    (bank U a b∩bank V c d).card≤e := by
  let K := (circleField ζ).toSubfield
  obtain ⟨σ,rule⟩ := physical_power root (e:=e) cop
  have valid {x : ℂ} (tr : ∃s : ℂ,s^n=1 ∧ x=s+s⁻¹) : Powered e K σ x := by
    obtain ⟨s,hs,rfl⟩ := tr
    have h := root_mem root hs
    refine ⟨K.add_mem h (K.inv_mem h),?_⟩
    exact CyclotomicPowerBounds.powered_trace σ rule (x:=⟨s,h⟩) (Subtype.ext hs)
  exact intersection en K σ U V (fun x hx => valid (u x hx)) (fun x hx => valid (v x hx)) bn dn ac

#print axioms affine
#print axioms intersection
#print axioms physical

end Erdos132.AmbientPowerBanks
