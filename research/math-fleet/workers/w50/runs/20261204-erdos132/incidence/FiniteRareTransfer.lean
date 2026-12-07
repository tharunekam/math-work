import UniformFiniteProfile

namespace Erdos132.FiniteRareTransfer

open Finset
open scoped Classical

noncomputable section

/-- Count the ordered labels in a fiber, using precisely the supplied domain. -/
def multiplicity {E K : Type} (S : Finset E) (f : E → K) (a : K) : ℕ :=
  (S.filter (fun e => f e = a)).card

/-- Realized labels of multiplicity at most a given threshold. -/
def rareLabels {E K : Type} (S : Finset E) (f : E → K) (T : ℕ) : Finset K :=
  (S.image f).filter (fun a => multiplicity S f a ≤ T)

theorem multiplicity_profile {E K L : Type} (S : Finset E) (f : E → K)
    (g : E → L) (h : ∀ i j, g i = g j ↔ f i = f j) (i : E) :
    multiplicity S g (g i) = multiplicity S f (f i) := by
  unfold multiplicity
  congr 1
  apply Finset.filter_congr
  intro j _
  exact h j i

/-- The map between realized label fibers is injective; the codomain
need not carry a real order or even a ring structure. -/
theorem rare_card_le {E K L : Type} [Inhabited L]
    (S : Finset E) (f : E → K) (g : E → L) (T : ℕ)
    (h : ∀ i j, g i = g j ↔ f i = f j) :
    (rareLabels S f T).card ≤ (rareLabels S g T).card := by
  classical
  let relabel : K → L := fun a =>
    if ha : ∃ i ∈ S, f i = a then g ha.choose else default
  have at_label (i : E) (hi : i ∈ S) : relabel (f i) = g i := by
    have ex : ∃ j ∈ S, f j = f i := ⟨i,hi,rfl⟩
    change (if ha : ∃ j ∈ S, f j = f i then g ha.choose else default) = g i
    rw [dif_pos ex]
    exact (h ex.choose i).mpr ex.choose_spec.2
  have rep {a : K} (ha : a ∈ rareLabels S f T) :
      ∃ i ∈ S, f i = a :=
    mem_image.mp (mem_filter.mp ha).1
  have maps (a : K) (ha : a ∈ rareLabels S f T) :
      relabel a ∈ rareLabels S g T := by
    obtain ⟨i,hi,he⟩ := rep ha
    have hr : relabel a = g i := he ▸ at_label i hi
    have hm := (mem_filter.mp ha).2
    rw [← he] at hm
    rw [hr]
    apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨i,hi,rfl⟩,
      (multiplicity_profile S f g h i).le.trans hm⟩
  have inj : Set.InjOn relabel (↑(rareLabels S f T) : Set K) := by
    intro a ha b hb eq
    obtain ⟨i,hi,ai⟩ := rep ha
    obtain ⟨j,hj,bj⟩ := rep hb
    rw [← ai, ← bj, at_label i hi, at_label j hj] at eq
    exact ai.symm.trans (((h i j).mp eq).trans bj)
  exact card_le_card_of_injOn relabel maps inj

theorem rare_card_profile {E K L : Type} [Inhabited K] [Inhabited L]
    (S : Finset E) (f : E → K) (g : E → L) (T : ℕ)
    (h : ∀ i j, g i = g j ↔ f i = f j) :
    (rareLabels S g T).card = (rareLabels S f T).card := by
  exact le_antisymm (rare_card_le S g f T (fun i j => (h i j).symm))
    (rare_card_le S f g T h)

open UniformFiniteProfile (sq labels)

/-- The off-diagonal ordered fiber has twice the unordered multiplicity.
Using the threshold 2|V| is therefore the exact rarity criterion. -/
def planeRareCount {V K : Type} [Fintype V] [CommRing K]
    (P : V → Fin 2 → K) : ℕ :=
  (rareLabels (Finset.univ.filter (fun e : V × V => e.1 ≠ e.2))
    (labels P) (2 * Fintype.card V)).card

theorem planar_rare_profile {V K : Type} [Fintype V] [CommRing K]
    (P : V → Fin 2 → ℝ) (Q : V → Fin 2 → K)
    (h : ∀ i j k l, sq Q i j = sq Q k l ↔ sq P i j = sq P k l) :
    planeRareCount Q = planeRareCount P := by
  unfold planeRareCount
  exact rare_card_profile _ (labels P) (labels Q) _ (fun i j => h i.1 i.2 j.1 j.2)

/-- A fixed-cardinality finite-field lower bound, valid at every sufficiently
large prime, transfers to the real plane once simultaneous specialization
has been established. Nonisotropic off-diagonal labels are carried by the
diagonal comparison, not silently assumed in the target field. -/
theorem lower_bound_from_large_primes (V : Type) [Fintype V] (B R : ℕ)
    (specialize : ∀ (I : Type) [Fintype I] (P : I → V → Fin 2 → ℝ) (b : ℕ),
      ∃ p : ℕ, b < p ∧ p.Prime ∧ ∃ Q : I → V → Fin 2 → ZMod p,
        ∀ a b : I, ∀ i j k l : V,
          sq (Q a) i j = sq (Q b) k l ↔ sq (P a) i j = sq (P b) k l)
    (bound : ∀ p : ℕ, B < p → p.Prime → ∀ Q : V → Fin 2 → ZMod p,
      (∀ i j, i ≠ j → sq Q i j ≠ 0) → R ≤ planeRareCount Q)
    (P : V → Fin 2 → ℝ) (hP : ∀ i j, i ≠ j → sq P i j ≠ 0) :
    R ≤ planeRareCount P := by
  obtain ⟨p,hp,hprime,hall⟩ :=
    UniformFiniteProfile.common_prime_for_planar_profiles V B specialize
  obtain ⟨Q,hQ⟩ := hall P
  have hn (i j : V) (hne : i ≠ j) : sq Q i j ≠ 0 := by
    intro hz
    have he : sq Q i j = sq Q i i := by simpa [sq] using hz
    apply hP i j hne
    have he' := (hQ i j i i).mp he
    simpa [sq] using he'
  rw [← planar_rare_profile P Q hQ]
  exact bound p hp hprime Q hn

end
end Erdos132.FiniteRareTransfer

#print axioms Erdos132.FiniteRareTransfer.multiplicity_profile
#print axioms Erdos132.FiniteRareTransfer.rare_card_le
#print axioms Erdos132.FiniteRareTransfer.rare_card_profile
#print axioms Erdos132.FiniteRareTransfer.planar_rare_profile
#print axioms Erdos132.FiniteRareTransfer.lower_bound_from_large_primes
