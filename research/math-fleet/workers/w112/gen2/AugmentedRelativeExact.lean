import RelativeChains

/-! Relative exactness in every cardinal grade of the full integral simplex. -/
namespace W112.AugmentedRelativeExact

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m : ℕ}

def augmented (X : Family m) : Family m := insert ∅ X

def ExactOutside (X : Family m) : Prop :=
  ∀ q (c : Face m → ℤ), Grade q c → (∀ s, s ∉ augmented X → bd c s = 0) →
    ∃ f : Face m → ℤ, Grade (q+1) f ∧ ∀ t, t ∉ augmented X → bd f t = c t

/-- The actual registered boundary lowers cardinal grade by one. -/
theorem boundary_grade {q : ℕ} {c : Face m → ℤ} (hc : Grade (q+1) c) : Grade q (bd c) := by
  classical
  intro t hn
  by_contra wrong
  apply hn
  unfold bd
  apply Finset.sum_eq_zero
  intro v hv
  have fresh := (Finset.mem_sdiff.mp hv).2
  have z : c (insert v t) = 0 := by
    by_contra h
    have g := hc _ h
    rw [Finset.card_insert_of_notMem fresh] at g
    omega
  rw [z,mul_zero]

private theorem zero_on_low {X : Family m} (vertices : ∀ v : Fin m, {v} ∈ X)
    {q : ℕ} (low : q ≤ 1) {c : Face m → ℤ} (hc : Grade q c) {s : Face m}
    (hs : s ∉ augmented X) : c s = 0 := by
  by_contra ne
  have sz := hc s ne
  by_cases empty : s.card=0
  · have eq := Finset.card_eq_zero.mp empty
    exact hs (by rw [eq];exact Finset.mem_insert_self _ _)
  · obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
    exact hs (Finset.mem_insert_of_mem (by rw [eq];exact vertices v))

/-- Absolute acyclicity fills each relative cycle, including grades zero and one. -/
theorem exact_outside_of_acyclic (a : Fin m) {X : Family m} (cx : IsComplex X)
    (vertices : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) : ExactOutside X := by
  intro q c hc rel
  by_cases low : q ≤ 1
  · refine ⟨0,fun _ hn => False.elim (hn rfl),?_⟩
    intro t ht
    rw [zero_on_low vertices low hc ht]
    simp [bd]
  obtain ⟨p,hq⟩ : ∃ p, q=p+2 := ⟨q-2,by omega⟩
  subst q
  have grade := boundary_grade (q:=p+1) hc
  have chain : IsChain X p (bd c) := by
    intro t hn
    have hg := grade t hn
    have old : t ∈ augmented X := by by_contra h;exact hn (rel t h)
    rcases Finset.mem_insert.mp old with empty | present
    · have zero : t.card=0 := by rw [empty,Finset.card_empty]
      omega
    · exact ⟨present,hg⟩
  obtain ⟨f,hf,hfc⟩ := projected_boundary_lift a cx ax c hc chain
  exact ⟨f,hf,fun t ht => hfc t (fun h => ht (Finset.mem_insert_of_mem h))⟩

/-- Exactness outside X and the simplex contraction fill every absolute cycle on X. -/
theorem acyclic_of_exact_outside (a : Fin m) {X : Family m} (exactness : ExactOutside X) :
    Acyclic X := by
  intro p c chain closed
  have afull : Acyclic (Finset.univ : Family m) := acyclic_cone a (fun _ _ => Finset.mem_univ _)
  have full : IsChain (Finset.univ : Family m) p c := fun s h => ⟨Finset.mem_univ _,(chain s h).2⟩
  obtain ⟨d,hd,dc⟩ := afull p c full closed
  have gd : Grade (p+2) d := fun s h => (hd s h).2
  have rel (t : Face m) (ht : t ∉ augmented X) : bd d t=0 := by
    rw [dc]
    by_contra h
    exact ht (Finset.mem_insert_of_mem (chain t h).1)
  obtain ⟨f,hf,fd⟩ := exactness (p+2) d gd rel
  have gb := boundary_grade hf
  let b : Face m → ℤ := fun s => d s + (-1) * bd f s
  refine ⟨b,?_,?_⟩
  · intro s hs
    have sz : s.card=p+2 := by
      by_cases h : d s=0
      · apply gb s
        intro hz
        exact hs (by simp [b,h,hz])
      · exact gd s h
    refine ⟨?_,sz⟩
    by_contra absent
    have outside : s ∉ augmented X := by
      intro mem
      rcases Finset.mem_insert.mp mem with empty | inside
      · have zero : s.card=0 := by rw [empty,Finset.card_empty]
        omega
      · exact absent inside
    exact hs (by dsimp [b];rw [fd s outside];ring)
  · intro s
    change bd (fun t => d t + (-1) * bd f t) s = c s
    rw [bd_add_mul,bd_bd,dc];ring

/-- The full-grade relative criterion uses the registered integral acyclicity. -/
theorem acyclic_iff_exact_outside (a : Fin m) {X : Family m} (cx : IsComplex X)
    (vertices : ∀ v : Fin m, {v} ∈ X) : Acyclic X ↔ ExactOutside X :=
  ⟨exact_outside_of_acyclic a cx vertices,acyclic_of_exact_outside a⟩

end W112.AugmentedRelativeExact
