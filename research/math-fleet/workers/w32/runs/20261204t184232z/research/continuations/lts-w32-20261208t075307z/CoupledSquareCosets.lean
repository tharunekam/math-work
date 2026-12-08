import Mathlib

/- Research-only elementary interfaces for coupled square-coset masks. -/
namespace Fleet661

def coupledOpposite (a b : Option Bool) : Prop :=
  (a = some true ∧ b = some false) ∨
  (a = some false ∧ b = some true)

theorem coupled_same_fingerprint_opposite_at_none (a b c : Option Bool)
    (hbc : coupledOpposite b c)
    (hfp : coupledOpposite a b ↔ coupledOpposite a c) : a = none := by
  rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · subst b
    subst c
    cases a with
    | none => rfl
    | some v => cases v <;> simp [coupledOpposite] at hfp
  · subst b
    subst c
    cases a with
    | none => rfl
    | some v => cases v <;> simp [coupledOpposite] at hfp

theorem coupled_binary_completions_disjoint {ι : Type*}
    (b c : ι → Option Bool) (x : ι → Bool)
    (hbc : ∃ i, coupledOpposite (b i) (c i))
    (hb : ∀ i v, b i = some v → x i = v)
    (hc : ∀ i v, c i = some v → x i = v) : False := by
  obtain ⟨i, hi⟩ := hbc
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have u := hb i true h1
    have v := hc i false h2
    simp_all
  · have u := hb i false h1
    have v := hc i true h2
    simp_all

theorem coupled_restricted_completions_disjoint {ι : Type*}
    (a b c : ι → Option Bool) (x : ι → Bool)
    (hbc : ∃ i, coupledOpposite (b i) (c i))
    (hfp : ∀ i, coupledOpposite (a i) (b i) ↔ coupledOpposite (a i) (c i))
    (hb : ∀ i v, a i = none → b i = some v → x i = v)
    (hc : ∀ i v, a i = none → c i = some v → x i = v) : False := by
  obtain ⟨i, hi⟩ := hbc
  have ha := coupled_same_fingerprint_opposite_at_none (a i) (b i) (c i) hi (hfp i)
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have u := hb i true ha h1
    have v := hc i false ha h2
    simp_all
  · have u := hb i false ha h1
    have v := hc i true ha h2
    simp_all

theorem coupled_square_coset_divisor {R : Type*} [CommRing R]
    (g l m s t : R) (hl : g ∣ l) (hm : g ∣ m) :
    g ^ 2 ∣ l ^ 2 * s - m ^ 2 * t := by
  rcases hl with ⟨u, rfl⟩
  rcases hm with ⟨v, rfl⟩
  refine ⟨u ^ 2 * s - v ^ 2 * t, ?_⟩
  ring

end Fleet661
