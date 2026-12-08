import RebaseOriginalMarkedPairDomains

open Finset OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- Starting from the arbitrary marks on a single original rectangle,
find a bounded list of genuine distinct pairs and straighten all their
two vector-valued endpoint maps together. The only discarded original
sites are the prescribed thin rows and terminal remainder. -/
theorem straighten_all_rebased_original_pairs {P W : ℕ} [Fact P.Prime]
    {G H V : Type} [AddCommGroup G] [AddCommGroup V] [Fintype H] [Nonempty H]
    (A : Set (G × H)) (F : G → H → V) (a q : G) (S : Finset (Fin W × H))
    (original : ∀ w ∈ S, (a+w.1.val • q,w.2) ∈ A)
    (law : ∀ y, IsAddFreimanHom 6 {x : G | (x,y) ∈ A} Set.univ (fun x => F x y))
    (h T u : ℕ) (up : 0<u) (fits : W≤P) (wrap : 6*(W-1)<P)
    (budget : Fintype.card H*Fintype.card H*u≤h*(h-1)*T)
    {η : ℝ} (ep : 0<η) (mass : η*(P:ℝ)*(Fintype.card H:ℝ)≤(u:ℝ))
    (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    ∃ (pairs : List (H × H)) (E : Finset (Fin W × H))
      (D : Fin pairs.length → Finset (ZMod P)), E ⊆ S ∧
      E.card<W*(h-1)+T ∧ pairs.length*u≤S.card ∧
      (∀ i, (pairs.get i).1≠(pairs.get i).2 ∧ η≤density (D i) ∧
        ∀ x ∈ D i, ∃ j : Fin W, x.val=j.val ∧ (j,(pairs.get i).1) ∈ S ∧ (j,(pairs.get i).2) ∈ S) ∧
      (∀ w ∈ S, w ∈ E ∨ ∃ i, ((w.1.val:ℕ):ZMod P) ∈ D i) ∧
      let U := uniformFreimanRank η r
      let R := max 1 ((pairs.length:ℝ)*(U:ℝ))
      let ρ := min 1 (η/(8*max 1 (U:ℝ)))
      ∀ C : ℕ, 0<C → (4*C)^2≤P → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
      ∃ (d K : ℕ) (len : Fin (P/K) → ℕ),
        0<d ∧ (d:ZMod P)≠0 ∧ 0<K ∧ Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧
        (∀ b, K≤len b ∧ C*(d*len b)≤P ∧ b.val*K+len b≤P) ∧
        Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
          (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)) ∧
        ∀ i, ∃ e₀ e₁ : V, ∀ b, ∃ c₀ c₁ : V, ∀ j : Fin (len b),
          let x := (d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)
          x ∈ D i → F (a+x.val • q) (pairs.get i).1=c₀+j.val • e₀ ∧
            F (a+x.val • q) (pairs.get i).2=c₁+j.val • e₁ := by
  classical
  obtain ⟨pairs,E,D,sub,small,count,rows,cover⟩ :=
    rebase_original_marked_pair_domains S h T u up fits budget mass
  refine ⟨pairs,E,D,sub,small,count,rows,cover,?_⟩
  have short (i) (x) (hx : x ∈ D i) : x.val≤W-1 := by
    obtain ⟨j,eq,_,_⟩ := (rows i).2.2 x hx
    rw [eq]
    have bound := j.isLt
    omega
  have hits (i) (x) (hx : x ∈ D i) :
      (a+x.val • q,(pairs.get i).1) ∈ A ∧ (a+x.val • q,(pairs.get i).2) ∈ A := by
    obtain ⟨j,eq,first,second⟩ := (rows i).2.2 x hx
    rw [eq]
    exact ⟨original _ first,original _ second⟩
  obtain ⟨_,blocks⟩ := straighten_original_rebased_height_pairs A F law D a q
    (fun i => (pairs.get i).1) (fun i => (pairs.get i).2) wrap short hits ep r rp power
  intro U R ρ C cp cap room
  obtain ⟨d,K,len,dp,nz,kp,wide,shape,bij,models⟩ := blocks C cp cap room
  exact ⟨d,K,len,dp,nz,kp,wide,shape,bij,fun i => models i (rows i).2.1⟩

end E138Regularity.PhysicalProbeSampling
