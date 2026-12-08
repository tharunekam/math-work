import OriginalCompleteBiaffineCellModels

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- On an arbitrary marked ordinary planar rectangle whose retained
original rows are affine, take the actual horizontal six-Freiman laws
to an exhaustive list of original-field, vector-valued biaffine
models. All thick horizontal pairs choose a single rebased prime
partition; the explicit loss counts original sites. -/
theorem complete_planar_original_pair_stage {P p W H : ℕ} [Fact P.Prime] [Fact p.Prime]
    [Nonempty (Fin H)] {G I : Type} [AddCommGroup G]
    (A : Set (G × Fin H)) (F : G → Fin H → I → ZMod p) (a q : G)
    (S : Finset (Fin W × Fin H)) (inside : ∀ w ∈ S, (a+w.1.val • q,w.2) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {z : G | (z,y) ∈ A} Set.univ (fun z => F z y))
    (rows : ∀ k : Fin W, ∃ c m : I → ZMod p, ∀ y, (k,y) ∈ S → ∀ v,
      F (a+k.val • q) y v=c v+(y.val:ZMod p)*m v)
    (h T u : ℕ) (up : 0<u) (height : H≤p) (fits : W≤P) (wrap : 6*(W-1)<P)
    (budget : H*H*u≤h*(h-1)*T) {η : ℝ} (ep : 0<η) (mass : η*(P:ℝ)*H≤(u:ℝ))
    (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    ∃ (J : ℕ) (E : Finset (Fin W × Fin H)), E ⊆ S ∧
      E.card<W*(h-1)+T ∧ J*u≤S.card ∧
      let U := uniformFreimanRank η r
      let R := max 1 ((J:ℝ)*(U:ℝ))
      let ρ := min 1 (η/(8*max 1 (U:ℝ)))
      ∀ C : ℕ, 0<C → (4*C)^2≤P → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
      ∃ (d K : ℕ) (len : Fin (P/K) → ℕ),
        0<d ∧ (d:ZMod P)≠0 ∧ 0<K ∧ Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧
        (∀ b, K≤len b ∧ C*(d*len b)≤P ∧ b.val*K+len b≤P) ∧
        Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
          (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)) ∧
        ∀ b, ∃ c₀ c₁ c₂ c₃ : Fin J → I → ZMod p, ∀ (j : Fin (len b)) (k : Fin W) (y : Fin H),
          ((d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)).val=k.val → (k,y) ∈ S → (k,y) ∉ E →
          ∃ i, ∀ v, F (a+k.val • q) y v=c₀ i v+(j.val:ZMod p)*c₁ i v+(y.val:ZMod p)*c₂ i v+
            ((j.val:ZMod p)*(y.val:ZMod p))*c₃ i v := by
  classical
  obtain ⟨pairs,E,D,sub,small,count,valid,covered,straight⟩ :=
    straighten_all_rebased_original_pairs A F a q S inside horizontal h T u up fits wrap
      (by simpa only [Fintype.card_fin] using budget) ep
      (by simpa only [Fintype.card_fin] using mass) r rp power
  refine ⟨pairs.length,E,sub,small,count,?_⟩
  intro U R ρ C cp cap room
  obtain ⟨d,K,len,dp,nz,kp,wide,shape,bij,models⟩ := straight C cp cap room
  refine ⟨d,K,len,dp,nz,kp,wide,shape,bij,?_⟩
  intro b
  apply original_complete_biaffine_cell_models F a q
    (fun j : Fin (len b) => (d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)) S E D
    (fun i => (pairs.get i).1) (fun i => (pairs.get i).2) (fun i => (valid i).1) height
    (fun i => (valid i).2.2) covered rows
  intro i
  obtain ⟨e₀,e₁,all⟩ := models i
  obtain ⟨c₀,c₁,atCell⟩ := all b
  exact ⟨c₀,e₀,c₁,e₁,atCell⟩

end E138Regularity.PhysicalProbeSampling
