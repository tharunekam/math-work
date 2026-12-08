import UniformOriginalPrimeCover

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- Start with arbitrary original domains, including empty domains.
Dropping all thin inputs costs at most η·|I|·p original pairs; every
remaining mark has an authentic affine law on the full partition. -/
theorem complete_sparse_family_prime_cover {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p))
    (f : ∀ i, ZMod p → V i) (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    {η : ℝ} (positive : 0 < η)
    (r : ℕ) (rp : 1 ≤ r) (power : 1 ≤ η*(4:ℝ)^r) :
    let T := uniformFreimanRank η r
    let R := max 1 ((Fintype.card I : ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    (∑ i, if η ≤ density (A i) then 0 else ((A i).card : ℝ)) ≤
        (Fintype.card I : ℝ)*(η*(p:ℝ)) ∧
      ∀ C : ℕ, 0 < C → (4*C)^2 ≤ p → 64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
      ∃ (q K : ℕ) (len : Fin (p/K) → ℕ),
        0 < q ∧ (q : ZMod p) ≠ 0 ∧ 0 < K ∧ Real.exp (Real.log (p:ℝ)/(64*R)) ≤ 2*(K:ℝ) ∧
        (∀ b, K ≤ len b ∧ C*(q*len b) ≤ p ∧ b.val*K+len b ≤ p) ∧
        Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
          (q : ZMod p)*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
        ∀ i, η ≤ density (A i) → ∃ slope : V i, ∀ b, ∃ c : V i, ∀ j : Fin (len b),
          let x := (q : ZMod p)*((b.val*K+j.val : ℕ) : ZMod p)
          x ∈ A i → f i x=c+j.val • slope := by
  classical
  intro T R ρ
  have pp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · calc
      _ ≤ ∑ _i : I, η*(p:ℝ) := by
        apply sum_le_sum
        intro i _
        split_ifs with h
        · exact mul_nonneg positive.le pp.le
        · have low : density (A i) < η := lt_of_not_ge h
          rw [density_eq_card,ZMod.card] at low
          exact ((div_lt_iff₀ pp).mp low).le
      _ = _ := by simp
  · intro C cp reserve room
    let Good := {i : I // η ≤ density (A i)}
    have hold (i : Good) : (A i.val).Nonempty := by
      apply Finset.card_pos.mp
      have h := positive.trans_le i.property
      rw [density_eq_card, ZMod.card] at h
      have num := (div_pos_iff_of_pos_right pp).mp h
      exact_mod_cast num
    obtain ⟨sets, ranks, cover⟩ := complete_quantitative_prime_freiman_cover
      (I := Good) (V := fun i => V i.val) (fun i => A i.val) hold
      (fun i => f i.val) (fun i => law i.val) (fun _ => r) (fun _ => rp)
      (fun i => power.trans (mul_le_mul_of_nonneg_right i.property (by positivity)))
    obtain ⟨_, total, rad, one, small⟩ := uniform_rank_and_radius positive
      (fun i : Good => i.property) (fun i => (sets i).card) ranks
    have number : Fintype.card Good ≤ Fintype.card I :=
      Fintype.card_le_of_injective (fun i : Good => i.val) Subtype.val_injective
    have maxRank : max 1 ((Fintype.card Good : ℝ)*(T:ℝ)) ≤ R :=
      max_le_max_left 1 (mul_le_mul_of_nonneg_right (by exact_mod_cast number) (by positivity))
    obtain ⟨q, K, slope, len, qp, nz, kp, wide, shape, bij, maps⟩ :=
      cover C R ρ cp reserve (le_max_left _ _) (total.trans maxRank) rad one small room
    exact ⟨q,K,len,qp,nz,kp,wide,shape,bij,fun i hi => ⟨slope ⟨i,hi⟩, maps ⟨i,hi⟩⟩⟩

end E138Regularity.Higher
