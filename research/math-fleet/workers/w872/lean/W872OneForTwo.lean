import W872AugmentationUpper
import W34Signed

/-! # A one-for-two exchange on a prescribed quartet -/

namespace W872OneForTwo

open W34B3 W34Maximum

/-- The nearer endpoint to c gives a feasible reflection of c. Together
with the interior site c+r-v it gives two distinct new interval labels.
Maximal cardinality forces a triple collision after the exchange. -/
theorem quartet_exchange_blocked {N : ℕ} {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hB : IsBh A 3) (hmax : A.card = maxCard N 3)
    {l c v r : ℕ} (hl : l ∈ A) (hc : c ∈ A) (hv : v ∈ A) (hr : r ∈ A)
    (hlc : l < c) (hcv : c < v) (hvr : v < r) :
    ∃ d ∈ ({l, r} : Finset ℕ),
      let w₁ := 2*c-d
      let w₂ := c+r-v
      w₁ ∈ Finset.Icc l r ∧ w₂ ∈ Finset.Icc l r ∧
      w₁ ∉ A ∧ w₂ ∉ A ∧ w₁ ≠ w₂ ∧ ¬ IsBh ((A \ {c}) ∪ {w₁, w₂}) 3 := by
  classical
  obtain ⟨d, hend, hlo, hhi, hsum⟩ :
      ∃ d : ℕ, (d = l ∨ d = r) ∧ l ≤ 2*c-d ∧ 2*c-d ≤ r ∧ (2*c-d)+d = 2*c := by
    by_cases h : 2*c ≤ l+r
    · exact ⟨l, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨r, Or.inr rfl, by omega, by omega, by omega⟩
  have hd : d ∈ A := by
    rcases hend with h | h
    · exact h.symm ▸ hl
    · exact h.symm ▸ hr
  have hdc : d ≠ c := by rcases hend with h | h <;> omega
  have hdv : d ≠ v := by rcases hend with h | h <;> omega
  let w₁ := 2*c-d
  let w₂ := c+r-v
  have he₁ : w₁+d = c+c := by dsimp [w₁]; omega
  have he₂ : w₂+v = c+r := by dsimp [w₂]; omega
  have h₁ : w₁ ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have h₂ : w₂ ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf₁ : w₁ ∉ A := by
    intro h
    exact W34Signed.signedTriple_ne_mem hB hc hc hd h hdc hdc (by omega)
  have hf₂ : w₂ ∉ A := by
    intro h
    exact W34Signed.signedTriple_ne_mem hB hc hr hv h (by omega) (by omega) (by omega)
  have hne : w₁ ≠ w₂ := by
    intro heq
    exact hdv (W34Signed.signedTriple_unique hB hc hc hd hc hr hv (by omega) hdc hdc).1
  have hloc : Finset.Icc l r ⊆ Finset.Icc 1 N := by
    intro x hx
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (hs hl)).1.trans (Finset.mem_Icc.mp hx).1,
       (Finset.mem_Icc.mp hx).2.trans (Finset.mem_Icc.mp (hs hr)).2⟩
  have hE : ({w₁, w₂} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hloc h₁
    · exact hloc h₂
  have hdisj : Disjoint A ({w₁, w₂} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hf₁ hx
    · exact hf₂ hx
  have hgain : ({c} : Finset ℕ).card < ({w₁, w₂} : Finset ℕ).card := by
    simp [Finset.card_pair hne]
  have hD : ({c} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr hc
  have hblocked := W872AugmentationUpper.of_maximum (k := 1) hs hmax
    {c} hD (by simp) {w₁, w₂} hE hdisj hgain
  exact ⟨d, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hend,
    h₁, h₂, hf₁, hf₂, hne, hblocked⟩

/-- In a formal triple collision, let a,b,v be the multiplicities of
the two new sites and the old label v on one side. Equality in the c
and v coordinates determines all three multiplicities. -/
theorem two_coordinates_determine_counts
    {a b v a' b' v' : ℕ} (hcard : a+b+v ≤ 3) (hcard' : a'+b'+v' ≤ 3)
    (hc : 2*a+b = 2*a'+b') (hv : v+b' = v'+b) :
    a = a' ∧ b = b' ∧ v = v' := by
  omega

/-- The free-coordinate argument works in any abelian group admitting
the two displayed coordinate homomorphisms. The residual sums x and y
may use arbitrary other labels in their common kernel. -/
theorem separate_triple_sums {G : Type*} [AddCommGroup G]
    (C V : G →+ ℤ) {w₁ w₂ v x y : G}
    (hC₁ : C w₁ = 2) (hC₂ : C w₂ = 1) (hCv : C v = 0)
    (hV₁ : V w₁ = 0) (hV₂ : V w₂ = -1) (hVv : V v = 1)
    (hCx : C x = 0) (hCy : C y = 0) (hVx : V x = 0) (hVy : V y = 0)
    {a b n a' b' n' : ℕ} (hcard : a+b+n ≤ 3) (hcard' : a'+b'+n' ≤ 3)
    (he : a • w₁ + b • w₂ + n • v + x = a' • w₁ + b' • w₂ + n' • v + y) :
    a = a' ∧ b = b' ∧ n = n' ∧ x = y := by
  have hc := congrArg (fun z : G => C z) he
  have hv := congrArg (fun z : G => V z) he
  simp [map_nsmul, hC₁, hC₂, hCv, hCx, hCy, nsmul_eq_mul] at hc
  simp [map_nsmul, hV₁, hV₂, hVv, hVx, hVy, nsmul_eq_mul] at hv
  obtain ⟨rfl, rfl, rfl⟩ :=
    two_coordinates_determine_counts hcard hcard' (by omega) (by omega)
  exact ⟨rfl, rfl, rfl, add_left_cancel he⟩

end W872OneForTwo
