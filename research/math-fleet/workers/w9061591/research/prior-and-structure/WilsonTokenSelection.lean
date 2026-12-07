import WilsonFamilyConstruction

/-!
# Selecting a family of lattice observables

The regularity construction allows an arbitrary local insertion at each
mesh. Convergence, in contrast, quantifies over every token that is
actually supplied. The pullback below preserves the precise initial
family and all individual finite moments and smearings on chosen tokens.
-/

namespace W9061591.WilsonConstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

def retoken {g : GaugeGroup} (C : WilsonFamily g) {T : Type} (choose : T → C.Token) :
    WilsonFamily g :=
  { C with Token := T, insertion := fun N p t => C.insertion N p (choose t) }

theorem retoken_regular {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    {T : Type} (choose : T → C.Token) : WilsonRegularity (retoken C choose) where
  running := h.running
  continuous N p t x := h.continuous N p (choose t) x
  invariant N p t x := h.invariant N p (choose t) x
  localSupport t := h.localSupport (choose t)

theorem retoken_finiteMoment {g : GaugeGroup} (C : WilsonFamily g) {T : Type} (choose : T → C.Token)
    (N p : ℕ) {n : ℕ} (v : Fin n → T) (x : Fin n → Site (C.period p * C.denominator N)) :
    (retoken C choose).finiteMoment N p v x = C.finiteMoment N p (choose ∘ v) x := rfl

theorem retoken_smear {g : GaugeGroup} (C : WilsonFamily g) {T : Type} (choose : T → C.Token)
    (N p : ℕ) {n : ℕ} (v : Fin n → T) (t : WilsonFamily.SeparatedTest n) :
    (retoken C choose).smear N p v t = C.smear N p (choose ∘ v) t := rfl

theorem retoken_converges {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {F : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (h : C.Converges order F)
    {T : Type} (choose : T → C.Token) :
    (retoken C choose).Converges order (fun {_} v => F (choose ∘ v)) := by
  intro n v t
  exact h n (choose ∘ v) t

end W9061591.WilsonConstruction
