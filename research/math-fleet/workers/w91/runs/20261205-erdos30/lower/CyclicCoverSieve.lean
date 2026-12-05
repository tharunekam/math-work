import SquarefreeDivisorSieve
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! An intrinsic version of the primitive-point sieve for a map to a finite cyclic group. -/

namespace W91.CyclicCoverSieve

open W91.PrimitivePointSieve W91.SquarefreeDivisorSieve

variable {α G : Type*} [Fintype α] [DecidableEq α] [Group G]

/-- The class counted by a cyclic power cover, without choosing discrete logarithms. -/
noncomputable def powerClass (u : α → G) (d : ℕ) : Finset α := by
  classical
  exact Finset.univ.filter fun a => ∃ v : G, v^d = u a

omit [DecidableEq α] in
theorem powerClass_eq_divisibleClass (g : G) (full : ∀ v : G, ∃ k : ℕ, g^k = v)
    (u : α → G) (f : α → ℕ) (hf : ∀ a, g^(f a) = u a) (d : ℕ)
    (hd : d ∣ orderOf g) :
    powerClass u d = divisibleClass f d := by
  classical
  ext a
  simp only [powerClass,divisibleClass,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,rfl⟩ := full v
    have hpow : g^(k*d) = g^(f a) := by rw [pow_mul,hv,hf]
    exact ((pow_eq_pow_iff_modEq.mp hpow).dvd_iff hd).mp (dvd_mul_left d k)
  · rintro ⟨k,hk⟩
    refine ⟨g^k,?_⟩
    rw [← hf a,← pow_mul,hk,Nat.mul_comm k d]

/-- The input counts actual dth-power images of the point map, and the
output is a point of full order outside the specified exceptional set.
A cyclic group supplies its own ambient generator and coordinates. -/
theorem primitive_from_cover_counts [Fintype G] [IsCyclic G]
    (u : α → G) (P T : Finset ℕ)
    (hpartition : P ∪ T = (Fintype.card G).primeFactors) (hdisjoint : Disjoint P T)
    (exc : Finset α) (Q E : ℝ)
    (hc : ∀ B ⊆ (Fintype.card G).primeFactors,
      |((powerClass u (∏ p ∈ B, p)).card:ℝ) -
        Q / (((∏ p ∈ B, p):ℕ):ℝ)| ≤ E)
    (hmargin : ((T.card:ℝ)+1) * (2:ℝ)^P.card * E + (exc.card:ℝ) <
      (Q * ∏ p ∈ P, (1-(p:ℝ)⁻¹)) * (1-∑ p ∈ T, (p:ℝ)⁻¹)) :
    ∃ a : α, a ∉ exc ∧ orderOf (u a) = Fintype.card G := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at hg
  let h (i : Fin (Fintype.card G)) := g^i.val
  have hbij : Function.Bijective h := by
    apply (Fintype.bijective_iff_injective_and_card h).mpr
    refine ⟨?_,Fintype.card_fin _⟩
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) ?_ ?_ hij
    · change i.val < orderOf g
      rw [hg]
      exact i.isLt
    · change j.val < orderOf g
      rw [hg]
      exact j.isLt
  have full (v : G) : ∃ k : ℕ, g^k = v := by
    obtain ⟨i,hi⟩ := hbij.surjective v
    exact ⟨i.val,hi⟩
  choose f hf using fun a => full (u a)
  have hr (B : Finset ℕ) (hB : B ⊆ (Fintype.card G).primeFactors) :
      |((divisibleClass f (∏ p ∈ B, p)).card:ℝ) -
        Q / (((∏ p ∈ B, p):ℕ):ℝ)| ≤ E := by
    have hdiv : (∏ p ∈ B, p) ∣ orderOf g := by
      rw [hg]
      exact Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp (hB hp)).1.prime)
        (fun p hp => (Nat.mem_primeFactors.mp (hB hp)).2.1)
    rw [← powerClass_eq_divisibleClass g full u f hf _ hdiv]
    exact hc B hB
  obtain ⟨a,ha,horder⟩ := exists_of_divisor_counts g (Fintype.card G)
    Fintype.card_ne_zero hg f P T hpartition hdisjoint exc Q E hr hmargin
  exact ⟨a,ha,hf a ▸ horder⟩

end W91.CyclicCoverSieve
