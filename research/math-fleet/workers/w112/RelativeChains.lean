import OMAReductions.R_mo_364725_R2

/-!
# Projecting integral simplex boundaries onto missing ridges

All chains, coefficients and signs here are those of the registered MO-364725
statement. The criterion works for incomplete lower skeleta. The last theorem
specializes it to a complete lower skeleton.
-/

namespace W112.RelativeChains

open OMA.S_mo_364725 OMA.R_mo_364725_R2

variable {m p : ℕ}
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

def Grade (q : ℕ) (c : Face m → ℤ) : Prop := ∀ s, c s ≠ 0 → s.card = q

private theorem nonzero_coface {c : Face m → ℤ} {s : Face m} (hs : bd c s ≠ 0) :
    ∃ v : Fin m, v ∉ s ∧ c (insert v s) ≠ 0 := by
  classical
  by_contra hn
  apply hs
  unfold bd
  apply Finset.sum_eq_zero
  intro v hv
  have ha := (Finset.mem_sdiff.mp hv).2
  have hc : c (insert v s) = 0 := by
    by_contra h
    exact hn ⟨v, ha, h⟩
  rw [hc, mul_zero]

theorem boundary_is_chain {X : Family m} (hX : IsComplex X) {c : Face m → ℤ}
    (hc : IsChain X (p+1) c) : IsChain X p (bd c) := by
  intro s hs
  obtain ⟨v, hv, hvn⟩ := nonzero_coface hs
  obtain ⟨hm, hsize⟩ := hc _ hvn
  rw [Finset.card_insert_of_notMem hv] at hsize
  have hg : s.card = p+1 := by omega
  exact ⟨hX.2 _ hm _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _), hg⟩

/-- Coefficients away from X lift to an integral cycle precisely when the
boundary of their representative is a chain supported in X. -/
theorem cycle_lift_iff {X : Family m} (hX : IsComplex X) (ac : Acyclic X)
    (c : Face m → ℤ) (hc : Grade (p+2) c) :
    IsChain X p (bd c) ↔
      ∃ z : Face m → ℤ, Grade (p+2) z ∧ (∀ s, bd z s = 0) ∧
        ∀ s, s ∉ X → z s = c s := by
  constructor
  · intro hrel
    obtain ⟨d, hd, hbd⟩ := ac p (bd c) hrel (bd_bd c)
    refine ⟨fun s => c s + (-1) * d s, ?_, ?_, ?_⟩
    · intro s hn
      by_cases hc0 : c s = 0
      · have hd0 : d s ≠ 0 := fun h => hn (by simp [hc0, h])
        exact (hd s hd0).2
      · exact hc s hc0
    · intro s
      rw [bd_add_mul, hbd]
      ring
    · intro s hs
      have hd0 : d s = 0 := by
        by_contra h
        exact hs (hd s h).1
      simp [hd0]
  · rintro ⟨z, hz, closed, agrees⟩
    let d : Face m → ℤ := fun s => c s + (-1) * z s
    have hd : IsChain X (p+1) d := by
      intro s hn
      constructor
      · by_contra hs
        apply hn
        change c s + (-1) * z s = 0
        rw [agrees s hs]
        ring
      · by_cases hc0 : c s = 0
        · have hz0 : z s ≠ 0 := fun h => hn (by simp [d, hc0, h])
          exact hz s hz0
        · exact hc s hc0
    have heq : bd d = bd c := by
      funext s
      change bd (fun t => c t + (-1) * z t) s = bd c s
      rw [bd_add_mul, closed]
      ring
    rw [← heq]
    exact boundary_is_chain hX hd

/-- The same coefficient criterion can be realized by actual signed boundaries
of top simplices in the full simplex on the original vertex set. -/
theorem projected_boundary_lift {X : Family m} (a : Fin m) (hX : IsComplex X)
    (ac : Acyclic X) (c : Face m → ℤ) (hc : Grade (p+2) c)
    (hrel : IsChain X p (bd c)) :
    ∃ f : Face m → ℤ, Grade (p+3) f ∧ ∀ s, s ∉ X → bd f s = c s := by
  obtain ⟨z, hz, hclosed, hagree⟩ := (cycle_lift_iff hX ac c hc).mp hrel
  have acFull : Acyclic (Finset.univ : Family m) :=
    acyclic_cone a (fun _ _ => Finset.mem_univ _)
  have hzFull : IsChain (Finset.univ : Family m) (p+1) z :=
    fun s hs => ⟨Finset.mem_univ _, hz s hs⟩
  obtain ⟨f, hf, hbf⟩ := acFull (p+1) z hzFull hclosed
  exact ⟨f, fun s hs => (hf s hs).2, fun s hs => (hbf s).trans (hagree s hs)⟩

/-- With complete lower skeleton every assignment to missing ridges occurs as
the projection of an integral combination of actual top-simplex boundaries. -/
theorem all_projected_coefficients {X : Family m} (a : Fin m) (hX : IsComplex X)
    (ac : Acyclic X) (lower : ∀ s : Face m, s.card = p+1 → s ∈ X)
    (c : Face m → ℤ) (hc : Grade (p+2) c) :
    ∃ f : Face m → ℤ, Grade (p+3) f ∧ ∀ s, s ∉ X → bd f s = c s := by
  apply projected_boundary_lift a hX ac c hc
  intro s hs
  obtain ⟨v, hv, hnon⟩ := nonzero_coface hs
  have hg := hc _ hnon
  rw [Finset.card_insert_of_notMem hv] at hg
  have hsize : s.card = p+1 := by omega
  exact ⟨lower _ hsize, hsize⟩

end W112.RelativeChains
