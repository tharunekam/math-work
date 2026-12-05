import FleetHelpers.BlowupDensity

/-! Exact finite duality between clique-free hypergraphs and covering designs. -/

namespace FleetHelpers.CoveringDuality

open Finset

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def dual {n : ℕ} (r : ℕ) (H : Family n) : Family n :=
  (((univ : Finset (Fin n)).powersetCard r) \ H).image (fun e => eᶜ)

def Covers {n : ℕ} (t : ℕ) (D : Family n) : Prop :=
  ∀ T : Finset (Fin n), T.card = t → ∃ B ∈ D, T ⊆ B

theorem mem_dual {n r : ℕ} {H : Family n} {B : Finset (Fin n)} :
    B ∈ dual r H ↔ Bᶜ.card = r ∧ Bᶜ ∉ H := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨hsize, hmiss⟩ := mem_sdiff.mp he
    simpa only [compl_compl] using And.intro (mem_powersetCard.mp hsize).2 hmiss
  · rintro ⟨sz, hm⟩
    exact mem_image.mpr ⟨Bᶜ, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩, hm⟩,
      compl_compl B⟩

theorem dual_uniform {n : ℕ} (r : ℕ) (H : Family n) : (dual r H).IsUniform (n-r) := by
  intro B hb
  obtain ⟨e, he, rfl⟩ := mem_image.mp hb
  have sz := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  simp [card_compl, sz]

theorem dual_card {n r : ℕ} (H : Family n) (hu : H.IsUniform r) :
    (dual r H).card = n.choose r - H.card := by
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have inj : Function.Injective (fun e : Finset (Fin n) => eᶜ) := fun _ _ h =>
    by simpa only [compl_compl] using congrArg (fun e : Finset (Fin n) => eᶜ) h
  unfold dual
  rw [card_image_of_injective _ inj, card_sdiff_of_subset sub, card_powersetCard]
  simp

theorem dual_involution {n r : ℕ} (hr : r ≤ n) (H : Family n) (hu : H.IsUniform r) :
    dual (n-r) (dual r H) = H := by
  ext e
  simp only [mem_dual, compl_compl, card_compl, Fintype.card_fin]
  by_cases h : e ∈ H
  · simp [h, hu e h]
  · by_cases hs : e.card = r
    · simp [h,hs]
    · have le := e.card_le_univ
      simp only [Fintype.card_fin] at le
      have neq : n - e.card ≠ n - r := by omega
      simp [h,hs,neq]

theorem free_iff_dual_covers {n r k : ℕ} (hk : k ≤ n) (H : Family n) :
    (¬ H.ContainsCompleteHypergraph r k) ↔ Covers (n-k) (dual r H) := by
  constructor
  · intro hf T sz
    have hT : Tᶜ.card = k := by rw [card_compl, Fintype.card_fin, sz]; omega
    obtain ⟨e, he, hm⟩ : ∃ e ∈ Tᶜ.powersetCard r, e ∉ H := by
      by_contra! full
      exact hf ⟨Tᶜ,hT,full⟩
    obtain ⟨inside, card⟩ := mem_powersetCard.mp he
    refine ⟨eᶜ, mem_dual.mpr (by simpa only [compl_compl] using And.intro card hm), ?_⟩
    intro x hx
    exact mem_compl.mpr (fun hxe => (mem_compl.mp (inside hxe)) hx)
  · intro hc
    rintro ⟨S, hs, full⟩
    have hS : Sᶜ.card = n-k := by rw [card_compl, Fintype.card_fin, hs]
    obtain ⟨B, hB, covers⟩ := hc Sᶜ hS
    obtain ⟨sz, hm⟩ := mem_dual.mp hB
    apply hm
    apply full
    refine mem_powersetCard.mpr ⟨?_,sz⟩
    intro x hx
    by_contra hnot
    exact (mem_compl.mp hx) (covers (mem_compl.mpr hnot))

/-- The minimum number of blocks in an (n,n-r,n-k) covering equals choose(n,r) minus ex. -/
theorem least_cover_size {n r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    IsLeast {a : ℕ | ∃ D : Family n, D.IsUniform (n-r) ∧ Covers (n-k) D ∧ D.card = a}
      (n.choose r - Hypergraph.cliqueExtremalNumber n r k) := by
  classical
  obtain ⟨H, hu, hf, size⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n hrk
  constructor
  · exact ⟨dual r H, dual_uniform r H, (free_iff_dual_covers hkn H).mp hf,
      (dual_card H hu).trans (by rw [size])⟩
  · rintro a ⟨D, du, covers, rfl⟩
    let G := dual (n-r) D
    have hr : r ≤ n := hrk.trans hkn
    have sub : n-(n-r) = r := by omega
    have gu : G.IsUniform r := sub ▸ dual_uniform (n-r) D
    have gd : dual r G = D := by
      have h := dual_involution (Nat.sub_le n r) D du
      simpa only [sub] using h
    have gf := (free_iff_dual_covers (r := r) hkn G).mpr (gd.symm ▸ covers)
    have cap : G.card ≤ Hypergraph.cliqueExtremalNumber n r k := by
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
      apply le_sup
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_powerset.mpr (fun e he =>
        mem_powersetCard.mpr ⟨subset_univ _,gu e he⟩),gf⟩
    have dc := dual_card G gu
    rw [gd] at dc
    omega

end FleetHelpers.CoveringDuality
