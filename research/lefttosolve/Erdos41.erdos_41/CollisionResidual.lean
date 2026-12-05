import FormalConjectures.ErdosProblems.«41»

/-! Exact endpoint and residual triple identities for integer B₃ sequences. -/

namespace Erdos41.ColoredCollision

/-- A first vertex from a three-sum belongs to its equal representation. -/
theorem threeMatch {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hs : a + b + c = d + e + f) : a = d ∨ a = e ∨ a = f := by
  let X : Multiset ℕ := a ::ₘ b ::ₘ c ::ₘ 0
  let Y : Multiset ℕ := d ::ₘ e ::ₘ f ::ₘ 0
  have hXY : X = Y := by
    apply hA X Y
    · simpa [X] using And.intro ha (And.intro hb hc)
    · simpa [Y] using And.intro hd (And.intro he hf)
    · simp [X]
    · simp [Y]
    · simp [X, Y]
      omega
  have hmem : a ∈ Y := hXY ▸ (by simp [X] : a ∈ X)
  simpa [Y] using hmem

private theorem recover {ι : Type*} {L R : ι → ℕ}
    (hsep : ∀ i j, L i = R j → i = j) {i j k l : ι}
    (h : L i = R j ∨ L i = R k ∨ L i = R l) : L i = R i := by
  have step (x : ι) (he : L i = R x) : L i = R i := by
    have hx := hsep i x he
    subst x
    exact he
  exact h.elim (step _) (fun p => p.elim (step _) (step _))

/-- After the agreed positions of a pair of colored records cancel, three
residual slots determine their corresponding values. Repeated slots are allowed. -/
theorem residual_three {ι : Type*} {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (L R : ι → ℕ) (hL : ∀ i, L i ∈ A) (hR : ∀ i, R i ∈ A)
    (hsep : ∀ i j, L i = R j → i = j) (i j k : ι)
    (hs : L i + L j + L k = R i + R j + R k) :
    L i = R i ∧ L j = R j ∧ L k = R k := by
  exact ⟨recover hsep (threeMatch hA (hL i) (hL j) (hL k) (hR i) (hR j) (hR k) hs),
    recover hsep (threeMatch hA (hL j) (hL i) (hL k) (hR i) (hR j) (hR k) (by omega)),
    recover hsep (threeMatch hA (hL k) (hL i) (hL j) (hR i) (hR j) (hR k) (by omega))⟩

/-- Two uncancelled pair-difference records sharing their first positive
endpoint must have equal second positive endpoints. -/
theorem positive_endpoint {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c d b' c' d' : ℕ}
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (hnc : b ≠ c) (hnd : b ≠ d)
    (hs : a + b + c' + d' = a + b' + c + d) : b = b' := by
  have h := threeMatch hA hb hc' hd' hb' hc hd (by omega)
  exact h.elim id (fun p => p.elim (fun he => (hnc he).elim) (fun he => (hnd he).elim))

end Erdos41.ColoredCollision

#print axioms Erdos41.ColoredCollision.threeMatch
#print axioms Erdos41.ColoredCollision.residual_three
#print axioms Erdos41.ColoredCollision.positive_endpoint
