import IntervalFreimanPrimeRebase
import CompleteSparseFamilyPrimeCover

open Finset OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- At two original marked parent heights, all output coordinates can
be treated as a single paired Freiman map after moving the horizontal
interval to a fresh prime. The new prime may differ from the field
containing the output. Only the two actual endpoint incidences are used. -/
theorem original_rebased_height_pair_law {P n M : ℕ} [NeZero P]
    {G H V : Type*} [AddCommGroup G] [AddCommGroup V]
    (marks : Set (G × H)) (F : G → H → V)
    (law : ∀ y, IsAddFreimanHom n {x : G | (x,y) ∈ marks} Set.univ (fun x => F x y))
    (D : Finset (ZMod P)) (a q : G) (s t : H) (size : n*M<P)
    (short : ∀ x ∈ D, x.val≤M)
    (hits : ∀ x ∈ D, (a+x.val • q,s) ∈ marks ∧ (a+x.val • q,t) ∈ marks) :
    IsAddFreimanHom n (D : Set (ZMod P)) Set.univ
      (fun x => (F (a+x.val • q) s,F (a+x.val • q) t)) := by
  have onHeight (y : H) (hy : ∀ x ∈ D, (a+x.val • q,y) ∈ marks) :
      IsAddFreimanHom n (D : Set (ZMod P)) Set.univ (fun x => F (a+x.val • q) y) := by
    have liftLaw := interval_freiman_prime_rebase (D : Set (ZMod P))
      {z : G | (z,y) ∈ marks} a q n M size short hy
    exact (law y).comp liftLaw
  have left := onHeight s (fun x hx => (hits x hx).1)
  have right := onHeight t (fun x hx => (hits x hx).2)
  exact IsAddFreimanHom.superset (Set.subset_univ _) (left.prodMk right)

/-- Uniform straightening on a common small prime for all selected
pairs. Thin paired domains are charged in actual rebased horizontal
positions. All thick pairs share one horizontal progression partition,
and both endpoint outputs retain their actual parent coordinates. -/
theorem straighten_original_rebased_height_pairs {P n M : ℕ} [Fact P.Prime]
    {G H V : Type} [AddCommGroup G] [AddCommGroup V]
    (marks : Set (G × H)) (F : G → H → V)
    (law : ∀ y, IsAddFreimanHom 6 {x : G | (x,y) ∈ marks} Set.univ (fun x => F x y))
    (D : Fin n → Finset (ZMod P)) (a q : G) (s t : Fin n → H) (size : 6*M<P)
    (short : ∀ i, ∀ x ∈ D i, x.val≤M)
    (hits : ∀ i, ∀ x ∈ D i, (a+x.val • q,s i) ∈ marks ∧ (a+x.val • q,t i) ∈ marks)
    {η : ℝ} (ep : 0<η) (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    let T := uniformFreimanRank η r
    let R := max 1 ((n:ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    (∑ i, if η≤density (D i) then 0 else ((D i).card : ℝ))≤(n:ℝ)*(η*(P:ℝ)) ∧
      ∀ C : ℕ, 0<C → (4*C)^2≤P → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
      ∃ (d K : ℕ) (len : Fin (P/K) → ℕ),
        0<d ∧ (d:ZMod P)≠0 ∧ 0<K ∧ Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧
        (∀ b, K≤len b ∧ C*(d*len b)≤P ∧ b.val*K+len b≤P) ∧
        Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
          (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)) ∧
        ∀ i, η≤density (D i) → ∃ e₀ e₁ : V, ∀ b, ∃ c₀ c₁ : V, ∀ j : Fin (len b),
          let x := (d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)
          x ∈ D i → F (a+x.val • q) (s i)=c₀+j.val • e₀ ∧
            F (a+x.val • q) (t i)=c₁+j.val • e₁ := by
  classical
  let paired (i : Fin n) (x : ZMod P) := (F (a+x.val • q) (s i),F (a+x.val • q) (t i))
  have laws (i : Fin n) : IsAddFreimanHom 6 (D i : Set (ZMod P)) Set.univ (paired i) :=
    original_rebased_height_pair_law marks F law (D i) a q (s i) (t i) size (short i) (hits i)
  obtain ⟨loss,cover⟩ := complete_sparse_family_prime_cover D paired laws ep r rp power
  dsimp only at *
  constructor
  · simpa only [Fintype.card_fin] using loss
  intro C cp cap room
  obtain ⟨d,K,len,dp,nz,kp,wide,shape,bij,models⟩ := cover C cp cap
    (by simpa only [Fintype.card_fin] using room)
  refine ⟨d,K,len,dp,nz,kp,?_,shape,bij,?_⟩
  · simpa only [Fintype.card_fin] using wide
  intro i hi
  obtain ⟨e,all⟩ := models i hi
  refine ⟨e.1,e.2,?_⟩
  intro b
  obtain ⟨c,onBlock⟩ := all b
  refine ⟨c.1,c.2,?_⟩
  intro j hx
  have hit := onBlock j hx
  exact ⟨congrArg Prod.fst hit,congrArg Prod.snd hit⟩

end E138Regularity.PhysicalProbeSampling
