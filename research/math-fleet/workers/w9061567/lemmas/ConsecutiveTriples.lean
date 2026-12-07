import Mathlib

namespace OrderedTripleColoring

variable {Color : Type*}

/-- The packet condition on the first n positions of a sequence. -/
def Packet (g : ℕ → ℕ → ℕ → Color) (n : ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d < n →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

private theorem spread {g : ℕ → ℕ → ℕ → Color} {n a b c d : ℕ} {t : Color}
    (hp : Packet g n) (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd dn with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

/-- On any packet-consistent ordered sequence, its consecutive triples
determine whether all its increasing triples have a specified color. -/
theorem monochromatic_iff_consecutive {g : ℕ → ℕ → ℕ → Color} {n : ℕ}
    (hp : Packet g n) (t : Color) :
    (∀ i j k, i < j → j < k → k < n → g i j k = t) ↔
      (∀ i, i + 2 < n → g i (i+1) (i+2) = t) := by
  constructor
  · intro h i hin
    exact h i (i+1) (i+2) (by omega) (by omega) hin
  · intro hcon
    have aux : ∀ d i j k : ℕ, k - i = d → i < j → j < k → k < n → g i j k = t := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i j k dist ij jk kn
        by_cases adjacent : j = i+1
        · subst j
          by_cases consecutive : k = i+2
          · subst k
            exact hcon i kn
          · have hj : i+1 < k-1 := by omega
            have hk : k-1 < k := by omega
            have hl := ih ((k-1)-i) (by omega) i (i+1) (k-1) rfl (by omega) hj (by omega)
            have hr := ih (k-(i+1)) (by omega) (i+1) (k-1) k rfl hj hk kn
            exact (spread hp (by omega : i < i+1) hj hk kn hl hr).1
        · have hj : i+1 < j := by omega
          have hl := ih (j-i) (by omega) i (i+1) j rfl (by omega) hj (by omega)
          have hr := ih (k-(i+1)) (by omega) (i+1) j k rfl hj jk kn
          exact (spread hp (by omega : i < i+1) hj jk kn hl hr).2
    exact fun i j k => aux (k-i) i j k rfl

/-- Reindexing along an increasing enumeration applies the same criterion to
any ordered subset, with any color type. Only the first n values of s matter. -/
theorem subsequence_mono_iff_consecutive {Point : Type*} [Preorder Point]
    (g : Point → Point → Point → Color) (s : ℕ → Point) (n : ℕ) (t : Color)
    (hs : ∀ i j, i < j → j < n → s i < s j)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) :
    (∀ i j k, i < j → j < k → k < n → g (s i) (s j) (s k) = t) ↔
      (∀ i, i+2 < n → g (s i) (s (i+1)) (s (i+2)) = t) := by
  have pulled : Packet (fun i j k => g (s i) (s j) (s k)) n := by
    intro a b c d ab bc cd dn
    exact hp _ _ _ _ (hs a b ab (by omega)) (hs b c bc (by omega)) (hs c d cd dn)
  exact monochromatic_iff_consecutive pulled t

#print axioms monochromatic_iff_consecutive
#print axioms subsequence_mono_iff_consecutive

end OrderedTripleColoring
