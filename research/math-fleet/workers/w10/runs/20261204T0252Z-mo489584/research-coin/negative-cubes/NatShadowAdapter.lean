/- Append after TaggedShadow.lean. -/
namespace OMA.CoinCube489584

private def clip (X a : ℕ) : Fin (X+1) := ⟨min a X, by omega⟩

private def originalNat (X : ℕ) : Fin (X+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

private theorem original_clip (X a : ℕ) (h : a ≤ X) : originalNat X (clip X a) = a := by
  change min a X = a
  exact min_eq_left h

private theorem original_image_clip (X : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ X) :
    (A.image (clip X)).map (originalNat X) = A := by
  apply Finset.ext
  intro y
  constructor
  · intro hy
    obtain ⟨v, hv, hval⟩ := Finset.mem_map.mp hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [original_clip X a (hA a ha)] at hval
    exact hval ▸ ha
  · intro hy
    exact Finset.mem_map.mpr ⟨clip X y, Finset.mem_image.mpr ⟨y,hy,rfl⟩, original_clip X y (hA y hy)⟩

private theorem image_clip_erase (X : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ X)
    (s : ℕ) (hs : s ∈ A) :
    (A.erase s).image (clip X) = (A.image (clip X)).erase (clip X s) := by
  apply Finset.map_injective (originalNat X)
  rw [original_image_clip X (A.erase s) (fun a ha => hA a (Finset.mem_of_mem_erase ha)),
    Finset.map_erase, original_image_clip X A hA, original_clip X s (hA s hs)]

/-- Bounded natural tops and labels can use the finite-alphabet shadow theorem
directly. Path records and their decoded label sets may use unrestricted naturals. -/
theorem nat_pow_le_factorial_mul_paths {W : Type*} {T X k B : ℕ}
    (C : Finset (ℕ × Finset ℕ)) (P : Finset W) (top : W → ℕ) (labels : W → Finset ℕ)
    (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ (T+1)*(X+1))
    (hT : ∀ c ∈ C, c.1 ≤ T) (hX : ∀ c ∈ C, ∀ a ∈ c.2, a ≤ X)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * P.card := by
  classical
  let pack (c : ℕ × Finset ℕ) : Fin (T+1) × Finset (Fin (X+1)) :=
    (clip T c.1, c.2.image (clip X))
  have hinj : Set.InjOn pack ↑C := by
    intro c hc e he h
    have htop := congrArg (fun w : Fin (T+1) × Finset (Fin (X+1)) => originalNat T w.1) h
    have hlab := congrArg (fun w : Fin (T+1) × Finset (Fin (X+1)) => w.2.map (originalNat X)) h
    change originalNat T (clip T c.1) = originalNat T (clip T e.1) at htop
    change (c.2.image (clip X)).map (originalNat X) = (e.2.image (clip X)).map (originalNat X) at hlab
    rw [original_clip _ _ (hT c hc), original_clip _ _ (hT e he)] at htop
    rw [original_image_clip _ _ (hX c hc), original_image_clip _ _ (hX e he)] at hlab
    exact Prod.ext htop hlab
  let tag := (Fintype.equivFin (Fin (T+1) × Fin (X+1))).toEmbedding
  apply pow_le_factorial_mul_paths tag (C.image pack) P (fun w => clip T (top w))
    (fun w => (labels w).image (clip X)) hk hkB (by simpa using hBn)
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    have h := congrArg Finset.card (original_image_clip X c.2 (hX c hc))
    change (c.2.image (clip X)).card = k
    simpa only [Finset.card_map, hsize c hc] using h
  · rwa [Finset.card_image_of_injOn hinj]
  · intro v hv s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, hw, ht, hl⟩ := hpath c hc a ha
    refine ⟨w, hw, ?_, ?_⟩
    · change clip T (top w) = clip T c.1
      rw [ht]
    · change (labels w).image (clip X) = (c.2.image (clip X)).erase (clip X a)
      rw [hl, image_clip_erase X c.2 (hX c hc) a ha]

end OMA.CoinCube489584

#check OMA.CoinCube489584.nat_pow_le_factorial_mul_paths
#print axioms OMA.CoinCube489584.nat_pow_le_factorial_mul_paths
