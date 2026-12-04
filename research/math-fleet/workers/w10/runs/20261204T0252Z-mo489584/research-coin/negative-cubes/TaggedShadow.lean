import Mathlib

namespace OMA.CoinCube489584

/-- Encode a label together with one particular top into a common finite
alphabet. Tags prevent deletions of cubes at different tops from colliding. -/
def tagAt {τ α : Type*} {n : ℕ} (tag : τ × α ↪ Fin n) (t : τ) : α ↪ Fin n where
  toFun a := tag (t,a)
  inj' _ _ h := congrArg Prod.snd (tag.injective h)

/-- For nonempty faces, the tagged set uniquely determines both its top and
its constituent labels. -/
private theorem tagged_set_injective {τ α : Type*} {n : ℕ} (tag : τ × α ↪ Fin n)
    {u v : τ} {A B : Finset α} (hne : A.Nonempty)
    (he : A.map (tagAt tag u) = B.map (tagAt tag v)) : u = v ∧ A = B := by
  obtain ⟨a, ha⟩ := hne
  have hm := Finset.mem_map_of_mem (tagAt tag u) ha
  rw [he] at hm
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hm
  have hpair : (v,b) = (u,a) := tag.injective hb
  have htop : u = v := (congrArg Prod.fst hpair).symm
  subst v
  exact ⟨rfl, (Finset.map_injective (tagAt tag u)) he⟩

/-- If each one-label deletion from each nonempty uniform cube is recorded by
a path at the same top, the path count bounds the lower shadow. The conclusion
uses only integer binomial coefficients. -/
theorem choose_le_paths_of_tagged_cubes {τ α W : Type*} [DecidableEq α]
    {n k B : ℕ} (tag : τ × α ↪ Fin n) (C : Finset (τ × Finset α)) (P : Finset W)
    (top : W → τ) (labels : W → Finset α) (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ n)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B.choose k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    B.choose (k-1) ≤ P.card := by
  classical
  let encode : τ × Finset α → Finset (Fin n) := fun c => c.2.map (tagAt tag c.1)
  let F := C.image encode
  have hi : Set.InjOn encode ↑C := by
    intro c hc e _ h
    have hpos : 0 < c.2.card := by rw [hsize c hc]; omega
    obtain ⟨h1, h2⟩ := tagged_set_injective tag (Finset.card_pos.mp hpos) h
    exact Prod.ext h1 h2
  have hcard : F.card = C.card := Finset.card_image_of_injOn hi
  have hF : (F : Set (Finset (Fin n))).Sized k := by
    intro J hJ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hJ
    simpa [encode] using hsize c hc
  have hkk := Finset.kruskal_katona_lovasz_form (i := 1) (𝒜 := F) hk hkB hBn hF
    (hrich.trans_eq hcard.symm)
  have hbound : B.choose (k-1) ≤ F.shadow.card := by simpa using hkk
  let decode : W → Finset (Fin n) := fun w => (labels w).map (tagAt tag (top w))
  have hsub : F.shadow ⊆ P.image decode := by
    intro J hJ
    obtain ⟨G, hG, a, ha, rfl⟩ := Finset.mem_shadow_iff.mp hJ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨w, hw, ht, hl⟩ := hpath c hc s hs
    apply Finset.mem_image.mpr
    refine ⟨w, hw, ?_⟩
    change (labels w).map (tagAt tag (top w)) = (c.2.map (tagAt tag c.1)).erase _
    rw [ht, hl, Finset.map_erase]
  exact (hbound.trans (Finset.card_le_card hsub)).trans Finset.card_image_le

/-- A purely natural-power form of the shadow estimate at a given scale. -/
theorem pow_le_factorial_mul_paths {τ α W : Type*} [DecidableEq α]
    {n k B : ℕ} (tag : τ × α ↪ Fin n) (C : Finset (τ × Finset α)) (P : Finset W)
    (top : W → τ) (labels : W → Finset α) (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ n)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hpath : ∀ c ∈ C, ∀ s ∈ c.2, ∃ w ∈ P, top w = c.1 ∧ labels w = c.2.erase s) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * P.card := by
  have h := choose_le_paths_of_tagged_cubes tag C P top labels hk hkB hBn hsize
    ((Nat.choose_le_pow B k).trans hrich) hpath
  calc
    (B+1-(k-1))^(k-1) ≤ B.descFactorial (k-1) := Nat.pow_sub_le_descFactorial B (k-1)
    _ = (k-1).factorial * B.choose (k-1) := Nat.descFactorial_eq_factorial_mul_choose B (k-1)
    _ ≤ (k-1).factorial * P.card := Nat.mul_le_mul_left _ h

end OMA.CoinCube489584

#check OMA.CoinCube489584.choose_le_paths_of_tagged_cubes
#print axioms OMA.CoinCube489584.choose_le_paths_of_tagged_cubes

#check OMA.CoinCube489584.pow_le_factorial_mul_paths
#print axioms OMA.CoinCube489584.pow_le_factorial_mul_paths
