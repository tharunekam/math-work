import W19ThreeSummands

/-! The full open family as three iterations of ordinal exponentiation.
The iteration lengths are themselves arbitrary countable indecomposables.
The ordinary three nested word spaces are just the case of three lengths one.
Continuity of ordinal order types supplies no Ramsey limit theorem. -/
namespace W19TransfiniteLayers
open Order Ordinal Cardinal W19OrdinalFrontier W19ThreeSummands
universe u

noncomputable def layer (x t : Ordinal.{u}) : Ordinal.{u} := x ^ (ω ^ t)

theorem layer_zero (x : Ordinal.{u}) : layer x 0 = x := by simp [layer]

theorem layer_add (x r s : Ordinal.{u}) : layer x (r+s) = layer (layer x r) s := by
  simp only [layer, Ordinal.opow_add, Ordinal.opow_mul]

theorem layer_succ (x r : Ordinal.{u}) : layer x (r+1) = (layer x r) ^ ω := by
  rw [layer_add]
  simp [layer]

theorem layer_normal {x : Ordinal.{u}} (hx : 1 < x) : IsNormal (layer x) :=
  (Ordinal.isNormal_opow hx).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)

noncomputable def threeBlocks (a b c : Ordinal.{u}) : Ordinal.{u} :=
  layer (layer (layer ω (ω^a)) (ω^b)) (ω^c)

theorem threeBlocks_eq (a b c : Ordinal.{u}) :
    threeBlocks a b c = ω ^ (ω ^ (ω ^ a + ω ^ b + ω ^ c)) := by
  rw [threeBlocks, ← layer_add, ← layer_add]
  simp only [add_assoc,layer]

theorem first_blocks :
    threeBlocks (0 : Ordinal.{u}) 0 0 = (((ω : Ordinal.{u}) ^ ω) ^ ω) ^ ω := by
  simp [threeBlocks,layer]

theorem countable_add {a b : Ordinal.{u}} (ha : a.card ≤ ℵ₀) (hb : b.card ≤ ℵ₀) :
    (a+b).card ≤ ℵ₀ := by
  rw [Ordinal.card_add]
  calc
    _ ≤ ℵ₀ + ℵ₀ := add_le_add ha hb
    _ = ℵ₀ := by simp

/-- An exact reformulation of the ENTIRE positive three-summand conjecture.
Both sides are propositions; neither is assumed or concluded here in isolation. -/
theorem all_three_iff :
    (∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassD β → Ramsey β) ↔
    ∀ a b c : Ordinal.{u}, a.card ≤ ℵ₀ → b.card ≤ ℵ₀ → c.card ≤ ℵ₀ →
      b ≤ a → c ≤ b →
      OrdinalCardinalRamsey (threeBlocks a b c) (threeBlocks a b c) 3 := by
  constructor
  · intro hall a b c ha hb hc hba hcb
    let g : Ordinal.{u} := ω ^ a + ω ^ b + ω ^ c
    have hg : g.card ≤ ℵ₀ := countable_add
      (countable_add ((countable_omega_power_iff _).mpr ha) ((countable_omega_power_iff _).mpr hb))
      ((countable_omega_power_iff _).mpr hc)
    have hd : ClassD ((ω : Ordinal.{u}) ^ g) :=
      (ClassD_iff_three_summands _).mpr ⟨a,b,c,hba,hcb,rfl⟩
    simpa only [threeBlocks_eq,Ramsey,g] using hall _ ((countable_omega_power_iff _).mpr hg) hd
  · intro h β hβ hd
    obtain ⟨a,b,c,ha,hb,hc,hba,hcb,rfl⟩ := (countable_ClassD_iff_three_summands β hβ).mp hd
    simpa only [threeBlocks_eq,Ramsey] using h a b c ha hb hc hba hcb

end W19TransfiniteLayers
