import CompletePlanarOriginalPairStage
import PoolAllOriginalRebasedHeightPairs

open Finset OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- Complete the paired-height stage simultaneously for arbitrary
functions on different original sparse rectangles. Their exceptional
sets and biaffine alternatives remain separate, while every model is
defined on the same physical horizontal partition. -/
theorem complete_simultaneous_planar_pair_stage {P p W H m : ℕ} [Fact P.Prime] [Fact p.Prime]
    [Nonempty (Fin H)] {G I : Type} [AddCommGroup G]
    (A : Fin m → Set (G × Fin H)) (F : Fin m → G → Fin H → I → ZMod p)
    (a q : Fin m → G) (S : Fin m → Finset (Fin W × Fin H))
    (inside : ∀ i w, w ∈ S i → (a i+w.1.val • q i,w.2) ∈ A i)
    (horizontal : ∀ i y, IsAddFreimanHom 6 {z : G | (z,y) ∈ A i} Set.univ (fun z => F i z y))
    (rows : ∀ i (k : Fin W), ∃ c e : I → ZMod p, ∀ y, (k,y) ∈ S i → ∀ v,
      F i (a i+k.val • q i) y v=c v+(y.val:ZMod p)*e v)
    (h T u : ℕ) (up : 0<u) (height : H≤p) (fits : W≤P) (wrap : 6*(W-1)<P)
    (budget : H*H*u≤h*(h-1)*T) {η : ℝ} (ep : 0<η) (mass : η*(P:ℝ)*H≤(u:ℝ))
    (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    ∃ (J : Fin m → ℕ) (E : Fin m → Finset (Fin W × Fin H)),
      (∀ i, E i ⊆ S i ∧ (E i).card<W*(h-1)+T ∧ J i*u≤(S i).card) ∧
      (∑ i, J i)*u≤∑ i, (S i).card ∧
      let U := uniformFreimanRank η r
      let R := max 1 (((∑ i, J i : ℕ):ℝ)*(U:ℝ))
      let ρ := min 1 (η/(8*max 1 (U:ℝ)))
      ∀ C : ℕ, 0<C → (4*C)^2≤P → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
      ∃ (d K : ℕ) (len : Fin (P/K) → ℕ),
        0<d ∧ (d:ZMod P)≠0 ∧ 0<K ∧ Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧
        (∀ b, K≤len b ∧ C*(d*len b)≤P ∧ b.val*K+len b≤P) ∧
        Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
          (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)) ∧
        ∀ i b, ∃ c₀ c₁ c₂ c₃ : Fin (J i) → I → ZMod p, ∀ (j : Fin (len b)) (k : Fin W) (y : Fin H),
          ((d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)).val=k.val → (k,y) ∈ S i → (k,y) ∉ E i →
          ∃ v, ∀ z, F i (a i+k.val • q i) y z=c₀ v z+(j.val:ZMod p)*c₁ v z+(y.val:ZMod p)*c₂ v z+
            ((j.val:ZMod p)*(y.val:ZMod p))*c₃ v z := by
  classical
  choose pairs E D sub small count valid covered using fun i =>
    rebase_original_marked_pair_domains (S i) h T u up fits
      (by simpa only [Fintype.card_fin] using budget) (by simpa only [Fintype.card_fin] using mass)
  let J (i : Fin m) := (pairs i).length
  refine ⟨J,E,fun i => ⟨sub i,small i,count i⟩,?_,?_⟩
  · rw [Finset.sum_mul]
    exact sum_le_sum (fun i _ => count i)
  let s (i) (j : Fin (J i)) := ((pairs i).get j).1
  let t (i) (j : Fin (J i)) := ((pairs i).get j).2
  have short (i j) (x) (hx : x ∈ D i j) : x.val≤W-1 := by
    obtain ⟨k,eq,_,_⟩ := (valid i j).2.2 x hx
    rw [eq]
    have bound := k.isLt
    omega
  have hits (i j) (x) (hx : x ∈ D i j) :
      (a i+x.val • q i,s i j) ∈ A i ∧ (a i+x.val • q i,t i j) ∈ A i := by
    obtain ⟨k,eq,first,second⟩ := (valid i j).2.2 x hx
    rw [eq]
    exact ⟨inside i _ first,inside i _ second⟩
  intro U R ρ C cp cap room
  obtain ⟨d,K,len,dp,nz,kp,wide,shape,bij,models⟩ :=
    pool_all_original_rebased_height_pairs A F a q horizontal J D s t wrap short hits ep
      (fun i j => (valid i j).2.1) r rp power C cp cap room
  refine ⟨d,K,len,dp,nz,kp,wide,shape,bij,?_⟩
  intro i b
  apply original_complete_biaffine_cell_models (F i) (a i) (q i)
    (fun j : Fin (len b) => (d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)) (S i) (E i) (D i)
    (s i) (t i) (fun j => (valid i j).1) height (fun j => (valid i j).2.2) (covered i) (rows i)
  intro j
  obtain ⟨e₀,e₁,all⟩ := models i j
  obtain ⟨c₀,c₁,atCell⟩ := all b
  exact ⟨c₀,e₀,c₁,e₁,atCell⟩

end E138Regularity.PhysicalProbeSampling
