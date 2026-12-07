/-! Place `Bridge.lean` before this file. Coordinates are the registered integer cell origins. -/
namespace OblongCertificate
open OMA.S_mo_314229

/-- A large oblong starting in a corner patch must contain its far corner cell. -/
theorem large_oblong_covers_patch_corner {s k x y : ℕ} (r : Bool)
    (xs : x < s) (ys : y < s) (sk : s ≤ k) :
    x ≤ s - 1 ∧ s - 1 < x + wd k r ∧ y ≤ s - 1 ∧ s - 1 < y + ht k r := by
  cases r <;> simp [wd, ht] <;> omega

/-- Distinct large oblongs on one board cannot both start in the same corner patch. -/
theorem unique_large_oblong_in_patch {N g s : ℕ} {A : Finset ℕ} {row : ℕ → Entry g}
    (sep : Separated N A row) (k l : Fin (N + 1))
    (hk : (k : ℕ) ∈ A) (hl : (l : ℕ) ∈ A) (group : (row k).group = (row l).group)
    (kx : (row k).x < s) (ky : (row k).y < s)
    (lx : (row l).x < s) (ly : (row l).y < s)
    (sk : s ≤ (k : ℕ)) (sl : s ≤ (l : ℕ)) : k = l := by
  by_contra hne
  have separated := sep k l hk hl hne group
  obtain ⟨ka,kb,kc,kd⟩ := large_oblong_covers_patch_corner (row k).upright kx ky sk
  obtain ⟨la,lb,lc,ld⟩ := large_oblong_covers_patch_corner (row l).upright lx ly sl
  omega

/-- A small oblong cannot meet two opposite boundary strips if the board side is at least 3L. -/
theorem small_oblong_cannot_bridge_patches {s L k x p q : ℕ} (r : Bool)
    (hs : 3*L ≤ s) (hk : k < L) (hp : p < L) (hq : s-L ≤ q)
    (left : x ≤ p) (right : q < x + wd k r) : False := by
  cases r <;> simp [wd] at right <;> omega

#print axioms large_oblong_covers_patch_corner
#print axioms unique_large_oblong_in_patch
#print axioms small_oblong_cannot_bridge_patches

end OblongCertificate
