import StraightenOriginalRebasedHeightPairs

open Finset OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- Different original functions and different sparse marked sets share
one second horizontal step. The two heights in a pair always come from
the same function and its own genuine marked row. The rank depends on
the sum of the list lengths, so no common domain is required. -/
theorem pool_all_original_rebased_height_pairs {P m M : ℕ} [Fact P.Prime]
    {G H : Type} [AddCommGroup G] {V : Fin m → Type} [∀ i, AddCommGroup (V i)]
    (A : Fin m → Set (G × H)) (F : ∀ i, G → H → V i) (a q : Fin m → G)
    (law : ∀ i y, IsAddFreimanHom 6 {x : G | (x,y) ∈ A i} Set.univ (fun x => F i x y))
    (n : Fin m → ℕ) (D : ∀ i, Fin (n i) → Finset (ZMod P)) (s t : ∀ i, Fin (n i) → H)
    (size : 6*M<P) (short : ∀ i j, ∀ x ∈ D i j, x.val≤M)
    (hits : ∀ i j, ∀ x ∈ D i j, (a i+x.val • q i,s i j) ∈ A i ∧ (a i+x.val • q i,t i j) ∈ A i)
    {η : ℝ} (ep : 0<η) (thick : ∀ i j, η≤density (D i j))
    (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    let U := uniformFreimanRank η r
    let R := max 1 (((∑ i, n i : ℕ):ℝ)*(U:ℝ))
    let ρ := min 1 (η/(8*max 1 (U:ℝ)))
    ∀ C : ℕ, 0<C → (4*C)^2≤P → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
    ∃ (d K : ℕ) (len : Fin (P/K) → ℕ),
      0<d ∧ (d:ZMod P)≠0 ∧ 0<K ∧ Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧
      (∀ b, K≤len b ∧ C*(d*len b)≤P ∧ b.val*K+len b≤P) ∧
      Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
        (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)) ∧
      ∀ i j, ∃ e₀ e₁ : V i, ∀ b, ∃ c₀ c₁ : V i, ∀ k : Fin (len b),
        let x := (d:ZMod P)*((b.val*K+k.val:ℕ):ZMod P)
        x ∈ D i j → F i (a i+x.val • q i) (s i j)=c₀+k.val • e₀ ∧
          F i (a i+x.val • q i) (t i j)=c₁+k.val • e₁ := by
  classical
  let Index := (i : Fin m) × Fin (n i)
  let Dom (v : Index) := D v.1 v.2
  let val (v : Index) (x : ZMod P) := (F v.1 (a v.1+x.val • q v.1) (s v.1 v.2),
    F v.1 (a v.1+x.val • q v.1) (t v.1 v.2))
  have laws (v : Index) : IsAddFreimanHom 6 (Dom v : Set (ZMod P)) Set.univ (val v) :=
    original_rebased_height_pair_law (A v.1) (F v.1) (law v.1) (D v.1 v.2) (a v.1)
      (q v.1) (s v.1 v.2) (t v.1 v.2) size (short v.1 v.2) (hits v.1 v.2)
  have sizeIndex : Fintype.card Index=∑ i, n i := by simp [Index,Fintype.card_sigma]
  obtain ⟨_,cover⟩ := complete_sparse_family_prime_cover Dom val laws ep r rp power
  intro U R ρ C cp cap room
  obtain ⟨d,K,len,dp,nz,kp,wide,shape,bij,models⟩ :=
    cover C cp cap (by simpa only [sizeIndex] using room)
  refine ⟨d,K,len,dp,nz,kp,?_,shape,bij,?_⟩
  · simpa only [sizeIndex] using wide
  intro i j
  obtain ⟨e,all⟩ := models (⟨i,j⟩ : Index) (thick i j)
  refine ⟨e.1,e.2,?_⟩
  intro b
  obtain ⟨c,onBlock⟩ := all b
  refine ⟨c.1,c.2,?_⟩
  intro k hx
  have hit := onBlock k hx
  exact ⟨congrArg Prod.fst hit,congrArg Prod.snd hit⟩

end E138Regularity.PhysicalProbeSampling
