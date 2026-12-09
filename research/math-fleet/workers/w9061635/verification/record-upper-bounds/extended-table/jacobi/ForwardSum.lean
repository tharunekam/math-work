import RationalFiber
import PrimeFractionApproximation

namespace WilsonOneSided
open Finset

/-- A large enough reciprocal-prime mass forces a positive forward subset sum
within 1/K of an integer, for every assignment of nonzero numerators. The
polynomial mass threshold here uses the direct numerator/denominator fibers. -/
theorem forward_sum_of_reciprocal_mass {K : ℕ} (hK : 2 ≤ K) (S : Finset ℕ)
    (a : ℕ → ℕ) (prime : ∀ p ∈ S,p.Prime) (large : ∀ p ∈ S,K < p)
    (nonzero : ∀ p ∈ S,0 < a p ∧ a p < p)
    (heavy : ((K:ℝ)+1)^2*((K:ℝ)+2) < ∑ p ∈ S,1/(p:ℝ)) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ z : ℤ,
      0 < (∑ p ∈ T,(a p:ℝ)/p)-z ∧ (∑ p ∈ T,(a p:ℝ)/p)-z ≤ 1/(K:ℝ) := by
  classical
  let x := fun p : ℕ => (a p:ℝ)/p
  let w := fun p : ℕ => 1/(p:ℝ)
  let eps : ℝ := 1/(K:ℝ)
  have Kpos : 0 < K := by omega
  have KR : 0 < (K:ℝ) := by exact_mod_cast Kpos
  have ep : 0 < eps := by dsimp [eps]; positivity
  have eone : eps < 1 := (div_lt_one KR).mpr (by exact_mod_cast (show 1 < K by omega))
  have choosePair : ∀ p : ℕ, ∃ q : ℕ, ∃ b : ℤ, p ∈ S →
      0 < q ∧ q ≤ K ∧ 0 ≤ b ∧ b ≤ q ∧ w p ≤ (q:ℝ)*|x p-(b:ℝ)/q| ∧
        |x p-(b:ℝ)/q| ≤ eps/(q:ℝ) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨q,hq,qK,b,hb,bq,lo,hi⟩ :=
        prime_fraction_approximation Kpos (prime p hp) (large p hp) (nonzero p hp).1 (nonzero p hp).2
      exact ⟨q,b,fun _ => ⟨hq,qK,hb,bq,lo,hi⟩⟩
    · exact ⟨1,0,fun h => (hp h).elim⟩
  choose q b chosen using choosePair
  let key := fun p => (q p,b p)
  let V := S.image key
  let box := (range (K+1)).product (range (K+1))
  let encode := fun u : ℕ × ℕ => (u.1,(u.2:ℤ))
  have subset : V ⊆ box.image encode := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨_,qK,hb,bq,_,_⟩ := chosen p hp
    apply mem_image.mpr
    refine ⟨(q p,(b p).toNat),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    simp [encode,key,Int.toNat_of_nonneg hb]
  have vc : V.card ≤ (K+1)^2 := by
    calc
      _ ≤ (box.image encode).card := Finset.card_le_card subset
      _ ≤ box.card := Finset.card_image_le
      _ = (K+1)^2 := by simp [box,pow_two]
  by_contra none
  have bound (v : ℕ × ℤ) (hv : v ∈ V) :
      (∑ p ∈ S.filter (fun u => key u=v),w p) ≤ (K:ℝ)+2 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    let F := S.filter (fun u => key u=key t)
    have names (i : ℕ) (hi : i ∈ F) : q i=q t ∧ b i=b t := by
      have h := (mem_filter.mp hi).2
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    have interior (p : ℕ) (hp : p ∈ F) : p ∈ S := (mem_filter.mp hp).1
    have all (i : ℕ) (hi : i ∈ F) :
        0 < |x i-(b t:ℝ)/q t| ∧ |x i-(b t:ℝ)/q t| ≤ eps/(q t:ℝ) ∧
        w i ≤ (q t:ℝ)*|x i-(b t:ℝ)/q t| := by
      obtain ⟨_,_,_,_,lo,hi'⟩ := chosen i (interior i hi)
      obtain ⟨eqQ,eqB⟩ := names i hi
      rw [eqQ,eqB] at lo hi'
      have ipos := (prime i (interior i hi)).pos
      have wp : 0 < w i := by dsimp [w]; positivity
      have strict : 0 < |x i-(b t:ℝ)/q t| := by
        by_contra! bad
        have eq : |x i-(b t:ℝ)/q t|=0 := le_antisymm bad (abs_nonneg _)
        rw [eq,mul_zero] at lo
        linarith
      exact ⟨strict,hi',lo⟩
    have avoid (U : Finset ℕ) (sub : U ⊆ F) (hu : U.Nonempty) (z : ℤ) :
        ¬(0 < (∑ i ∈ U,x i)-z ∧ (∑ i ∈ U,x i)-z ≤ eps) := by
      intro value
      exact none ⟨U,by intro i hi; exact interior i (sub hi),hu,z,value⟩
    obtain ⟨qp,qK,_,_,_,_⟩ := chosen t ht
    have m := weight_in_rational_fiber F x w (b t) qp ep eone
      (fun i hi => ⟨(all i hi).1,(all i hi).2.1⟩) (fun i hi => (all i hi).2.2) avoid
    calc
      _ ≤ (q t:ℝ)*(1+2*eps) := m
      _ ≤ (K:ℝ)*(1+2*eps) := mul_le_mul_of_nonneg_right (by exact_mod_cast qK) (by positivity)
      _ = (K:ℝ)+2 := by dsimp [eps]; field_simp <;> ring
  have fibers : (∑ v ∈ V,∑ p ∈ S.filter (fun u => key u=v),w p)=∑ p ∈ S,w p :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem key hi) w
  have total : (∑ p ∈ S,w p) ≤ ((K:ℝ)+1)^2*((K:ℝ)+2) := by
    calc
      _ = ∑ v ∈ V,∑ p ∈ S.filter (fun u => key u=v),w p := fibers.symm
      _ ≤ ∑ _v ∈ V,(K:ℝ)+2 := Finset.sum_le_sum bound
      _ = (V.card:ℝ)*((K:ℝ)+2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast vc) (by positivity)
  exact (not_lt_of_ge total) heavy

#print axioms forward_sum_of_reciprocal_mass
end WilsonOneSided
