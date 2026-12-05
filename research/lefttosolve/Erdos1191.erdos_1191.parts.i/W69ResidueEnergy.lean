import W69Differences

/-! # Residue support controls the energy of disjoint digit bins -/

namespace Erdos1191Research

/-- Group a finite Sidon set into bins of width `t` and into its occupied
residues modulo `m`. All pairs in the same cell draw from one pool of positive
multiples of `m` below `t`, irrespective of the number and location of bins. -/
theorem residue_support_bin_energy (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t : ℕ) (hm : 0 < m) (ht : 0 < t) (J : Finset ℕ) :
    (∑ j ∈ J, (F.filter (fun a => a / t = j)).card ^ 2) ≤
      (F.image (fun a => a % m)).card * (F.card + 2 * ((t-1)/m)) := by
  classical
  let R := F.image (fun a => a % m)
  let B (j : ℕ) := F.filter (fun x => x / t = j)
  let W (p : ℕ × ℕ) := (B p.1).filter (fun x => x % m = p.2)
  let D := (Finset.range ((t-1)/m)).image (fun k => (k+1)*m)
  have loc {p : ℕ × ℕ} {x : ℕ} (h : x ∈ W p) :
      x ∈ F ∧ x / t = p.1 ∧ x % m = p.2 := by
    obtain ⟨hb,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨hf,hj⟩ := Finset.mem_filter.mp hb
    exact ⟨hf,hj,hr⟩
  have disj : ((J ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hp := loc hx
    have hq := loc hy
    exact hpq (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2))
  have allowed (p : ℕ × ℕ) (_ : p ∈ J ×ˢ R) (a : ℕ) (ha : a ∈ W p)
      (b : ℕ) (hb : b ∈ W p) (hlt : b < a) : a-b ∈ D := by
    have hquot := (loc ha).2.1.trans (loc hb).2.1.symm
    have hres := (loc ha).2.2.trans (loc hb).2.2.symm
    have short : a-b ≤ t-1 := by
      have h₁ := Nat.mod_add_div a t
      have h₂ := Nat.mod_add_div b t
      rw [hquot] at h₁
      have hrem := Nat.mod_lt a ht
      omega
    let k := a/m-b/m
    have he : k*m = a-b := by
      have h₁ := Nat.mod_add_div a m
      have h₂ := Nat.mod_add_div b m
      rw [hres] at h₁
      dsimp [k]
      rw [Nat.sub_mul, Nat.mul_comm (a/m) m, Nat.mul_comm (b/m) m]
      omega
    have hk : 0 < k := by
      by_contra! h
      have hz : k = 0 := by omega
      rw [hz, zero_mul] at he
      omega
    have hk' : k ≤ (t-1)/m := (Nat.le_div_iff_mul_le hm).mpr (he.trans_le short)
    refine Finset.mem_image.mpr ⟨k-1, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using he
  have energy := residue_bin_population_sq_sum J R F hF W D
    (fun _ _ _ hx => (loc hx).1) disj allowed
  have row (j : ℕ) : ∑ r ∈ R, (W (j,r)).card = (B j).card := by
    have pairwise : (R : Set ℕ).PairwiseDisjoint (fun r => W (j,r)) := by
      intro r _ s _ hrs
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hrs ((loc ha).2.2.symm.trans (loc hb).2.2)
    rw [← Finset.card_biUnion pairwise]
    apply congrArg Finset.card
    ext a
    constructor
    · intro ha
      obtain ⟨r,hr,har⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp har).1
    · intro ha
      have hF' := (Finset.mem_filter.mp ha).1
      exact Finset.mem_biUnion.mpr ⟨a%m, Finset.mem_image.mpr ⟨a,hF',rfl⟩,
        Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  simp_rw [row] at energy
  have allBins : (∑ j ∈ J, (B j).card) ≤ F.card := by
    have pairwise : (J : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [← Finset.card_biUnion pairwise]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hb).1
  have hc : D.card ≤ (t-1)/m := by
    have h : D.card ≤ (Finset.range ((t-1)/m)).card := Finset.card_image_le
    simpa only [Finset.card_range] using h
  exact energy.trans (Nat.mul_le_mul_left _ (by omega))

end Erdos1191Research
