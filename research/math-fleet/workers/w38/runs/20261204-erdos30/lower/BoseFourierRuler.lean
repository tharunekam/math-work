import BoseRelativeDifference
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Transport of finite-field relative difference sets to an integer cyclic
group, retaining their exact first Fourier coefficient. -/

namespace W38.BoseFourierRuler

noncomputable section

theorem transport_ruler {G : Type*} [AddCommGroup G] {M b : ℕ} [NeZero M]
    (e : ZMod M ≃+ G) (S : Finset G) (hs : IsSidon (S : Set G))
    (hc : S.card = b)
    (hfourier : ∀ χ : AddChar G ℂ, Function.Injective χ →
      ‖∑ g ∈ S, χ g‖^2 = (b : ℝ)) :
    ∃ T : Finset (ZMod M), IsSidon (T : Set (ZMod M)) ∧ T.card = b ∧
      ‖∑ z ∈ T, ZMod.stdAddChar z‖^2 = (b : ℝ) := by
  classical
  let T := S.map e.symm.toEmbedding
  have hmem (z : ZMod M) : z ∈ T ↔ e z ∈ S := by
    constructor
    · intro hz
      obtain ⟨g,hg,he⟩ := Finset.mem_map.mp hz
      have he' : e.symm g = z := he
      rw [← he', e.apply_symm_apply]
      exact hg
    · intro hz
      exact Finset.mem_map.mpr ⟨e z, hz, e.symm_apply_apply z⟩
  let χ := (ZMod.stdAddChar (N := M)).compAddMonoidHom e.symm.toAddMonoidHom
  have hχ : Function.Injective χ := ZMod.injective_stdAddChar.comp e.symm.injective
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw he
    have hsum : e x + e z = e y + e w := by simpa only [map_add] using congrArg e he
    rcases hs _ ((hmem x).mp hx) _ ((hmem y).mp hy) _ ((hmem z).mp hz)
        _ ((hmem w).mp hw) hsum with h | h
    · exact Or.inl ⟨e.injective h.1, e.injective h.2⟩
    · exact Or.inr ⟨e.injective h.1, e.injective h.2⟩
  · simpa only [T, Finset.card_map] using hc
  · dsimp only [T]
    rw [Finset.sum_map]
    exact hfourier χ hχ

theorem finite_field_ruler (F : Type*) [Field F] [Finite F] (p M : ℕ)
    [Fact p.Prime] [CharP F p] [NeZero M] (hq : 2 < Nat.card F)
    (hM : M = (Nat.card F)^2 - 1) :
    ∃ T : Finset (ZMod M), IsSidon (T : Set (ZMod M)) ∧ T.card = Nat.card F ∧
      ‖∑ z ∈ T, ZMod.stdAddChar z‖^2 = (Nat.card F : ℝ) := by
  classical
  let E := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  have hE : Nat.card E = (Nat.card F)^2 := FiniteField.natCard_extension F p 2
  have hsiz : Fintype.card E = (Fintype.card F)^2 := by
    simpa only [← Nat.card_eq_fintype_card] using hE
  have hq' : 2 < Fintype.card F := by simpa only [← Nat.card_eq_fintype_card] using hq
  obtain ⟨S,hs,hc,hfourier⟩ := W38.BoseRelativeDifference.exists_sidon_faithful_ruler
    (F := F) (E := E) hsiz hq'
  have horder : Nat.card (Additive Eˣ) = M := by
    rw [hM, ← hE, Nat.card_eq_fintype_card, Fintype.card_additive,
      Fintype.card_units, Nat.card_eq_fintype_card]
  have e : ZMod M ≃+ Additive Eˣ := by
    rw [← horder]
    exact zmodAddCyclicAddEquiv (G := Additive Eˣ) inferInstance
  simpa only [Nat.card_eq_fintype_card] using transport_ruler e S hs hc hfourier

/-- For a prime power b>2, the same b-mark ruler in Z/(b²−1) is Sidon and
has squared first Fourier magnitude b. The letter M permits downstream use
with its existing non-zero-modulus instance. -/
theorem prime_power_ruler (p k M : ℕ) [NeZero M]
    (hp : p.Prime) (hk : k ≠ 0) (hq : 2 < p^k) (hM : M = (p^k)^2-1) :
    ∃ T : Finset (ZMod M), IsSidon (T : Set (ZMod M)) ∧ T.card = p^k ∧
      ‖∑ z ∈ T, ZMod.stdAddChar z‖^2 = ((p^k : ℕ) : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hcard := GaloisField.card p k hk
  have hq' : 2 < Nat.card (GaloisField p k) := by simpa only [hcard] using hq
  have hM' : M = (Nat.card (GaloisField p k))^2 - 1 := by simpa only [hcard] using hM
  simpa only [hcard] using finite_field_ruler (GaloisField p k) p M hq' hM'

end

end W38.BoseFourierRuler
