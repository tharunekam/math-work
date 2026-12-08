import CompleteSparseFamilyPrimeCover

open Finset OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The same initial one-dimensional prime partition straightens all
horizontal scalar frequencies and all original vector-valued height
anchors. Subsequent horizontal and vertical cells can inherit its single
ordinary step without resampling either family. -/
theorem joint_finite_horizontal_and_anchor_cover {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Fintype X] [Fintype Y]
    {V : Y → Type} [∀ j, AddCommGroup (V j)]
    (D : X → Finset (ZMod p)) (f : X → ZMod p → ZMod p)
    (A : Y → Finset (ZMod p)) (g : ∀ j, ZMod p → V j)
    (lx : ∀ i, IsAddFreimanHom 6 (D i : Set (ZMod p)) Set.univ (f i))
    (ly : ∀ j, IsAddFreimanHom 6 (A j : Set (ZMod p)) Set.univ (g j))
    {η : ℝ} (ep : 0<η) (dx : ∀ i, η≤density (D i)) (dy : ∀ j, η≤density (A j))
    (s C : ℕ) (sp : 1≤s) (power : 1≤η*(4:ℝ)^s) (cp : 0<C) (cap : (4*C)^2≤p)
    (space : 64*max 1 (((Fintype.card X+Fintype.card Y:ℕ):ℝ)*(uniformFreimanRank η s:ℝ))*
      Real.log (64/min 1 (η/(8*max 1 (uniformFreimanRank η s:ℝ)))) ≤ Real.log (p:ℝ)) :
    ∃ (q K : ℕ) (len : Fin (p/K) → ℕ), 0<q ∧ (q:ZMod p)≠0 ∧ 0<K ∧
      Real.exp (Real.log (p:ℝ)/(64*max 1 (((Fintype.card X+Fintype.card Y:ℕ):ℝ)*(uniformFreimanRank η s:ℝ))))≤2*(K:ℝ) ∧
      (∀ b, K≤len b ∧ C*(q*len b)≤p ∧ b.val*K+len b≤p) ∧
      Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
        (q:ZMod p)*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      (∀ i, ∃ slope, ∀ b, ∃ a, ∀ t : Fin (len b),
        let x := (q:ZMod p)*((b.val*K+t.val:ℕ):ZMod p)
        x ∈ D i → f i x=a+t.val • slope) ∧
      (∀ j, ∃ slope, ∀ b, ∃ a, ∀ t : Fin (len b),
        let x := (q:ZMod p)*((b.val*K+t.val:ℕ):ZMod p)
        x ∈ A j → g j x=a+t.val • slope) := by
  classical
  let W : X ⊕ Y → Type := Sum.elim (fun _ => ZMod p) V
  letI : ∀ i, AddCommGroup (W i) := by
    intro i
    cases i with
    | inl i => exact inferInstanceAs (AddCommGroup (ZMod p))
    | inr j => exact inferInstanceAs (AddCommGroup (V j))
  let dom : X ⊕ Y → Finset (ZMod p) := Sum.elim D A
  let value : ∀ i, ZMod p → W i
    | .inl i => f i
    | .inr j => g j
  have law (i) : IsAddFreimanHom 6 (dom i : Set (ZMod p)) Set.univ (value i) := by
    cases i with
    | inl i => exact lx i
    | inr j => exact ly j
  obtain ⟨_,cover⟩ := complete_sparse_family_prime_cover dom value law ep s sp power
  obtain ⟨q,K,len,qp,nz,kp,wide,bounds,bij,models⟩ := cover C cp cap
    (by simpa only [Fintype.card_sum] using space)
  exact ⟨q,K,len,qp,nz,kp,by simpa only [Fintype.card_sum] using wide,
    bounds,bij,fun i => models (.inl i) (dx i),fun j => models (.inr j) (dy j)⟩

/-- The same initial one-dimensional prime partition straightens all
horizontal scalar frequencies and all original vector-valued height
anchors. Subsequent horizontal and vertical cells can inherit its single
ordinary step without resampling either family. -/
theorem joint_horizontal_and_anchor_cover {p m n : ℕ} [Fact p.Prime]
    {V : Fin n → Type} [∀ j, AddCommGroup (V j)]
    (D : Fin m → Finset (ZMod p)) (f : Fin m → ZMod p → ZMod p)
    (A : Fin n → Finset (ZMod p)) (g : ∀ j, ZMod p → V j)
    (lx : ∀ i, IsAddFreimanHom 6 (D i : Set (ZMod p)) Set.univ (f i))
    (ly : ∀ j, IsAddFreimanHom 6 (A j : Set (ZMod p)) Set.univ (g j))
    {η : ℝ} (ep : 0<η) (dx : ∀ i, η≤density (D i)) (dy : ∀ j, η≤density (A j))
    (s C : ℕ) (sp : 1≤s) (power : 1≤η*(4:ℝ)^s) (cp : 0<C) (cap : (4*C)^2≤p)
    (space : 64*max 1 (((m+n:ℕ):ℝ)*(uniformFreimanRank η s:ℝ))*
      Real.log (64/min 1 (η/(8*max 1 (uniformFreimanRank η s:ℝ)))) ≤ Real.log (p:ℝ)) :
    ∃ (q K : ℕ) (len : Fin (p/K) → ℕ), 0<q ∧ (q:ZMod p)≠0 ∧ 0<K ∧
      Real.exp (Real.log (p:ℝ)/(64*max 1 (((m+n:ℕ):ℝ)*(uniformFreimanRank η s:ℝ))))≤2*(K:ℝ) ∧
      (∀ b, K≤len b ∧ C*(q*len b)≤p ∧ b.val*K+len b≤p) ∧
      Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
        (q:ZMod p)*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      (∀ i, ∃ slope, ∀ b, ∃ a, ∀ t : Fin (len b),
        let x := (q:ZMod p)*((b.val*K+t.val:ℕ):ZMod p)
        x ∈ D i → f i x=a+t.val • slope) ∧
      (∀ j, ∃ slope, ∀ b, ∃ a, ∀ t : Fin (len b),
        let x := (q:ZMod p)*((b.val*K+t.val:ℕ):ZMod p)
        x ∈ A j → g j x=a+t.val • slope) := by

  simpa only [Fintype.card_fin] using joint_finite_horizontal_and_anchor_cover D f A g lx ly
    ep dx dy s C sp power cp cap (by simpa only [Fintype.card_fin] using space)

end E138Regularity.PhysicalProbeSampling
