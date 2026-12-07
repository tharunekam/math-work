import WilsonFamilyConstruction

namespace W9061591.WilsonReindex
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter MeasureTheory

def meshSubsequence {g : GaugeGroup} (C : WilsonFamily g) (φ : ℕ → ℕ) (sm : StrictMono φ) : WilsonFamily g where
  period := C.period
  denominator := fun n => C.denominator (φ n)
  periodStrict := C.periodStrict
  denominatorStrict := C.denominatorStrict.comp sm
  beta := fun n p => C.beta (φ n) p
  haar := C.haar
  probability := C.probability
  invariantHaar := C.invariantHaar
  Token := C.Token
  insertion := fun n => C.insertion (φ n)

theorem regular {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    (φ : ℕ → ℕ) (sm : StrictMono φ) : WilsonRegularity (meshSubsequence C φ sm) := by
  constructor
  · obtain ⟨a,ha,run⟩ := h.running
    exact ⟨a,ha,fun ε he => sm.tendsto_atTop.eventually (run ε he)⟩
  · exact fun n p t x => h.continuous (φ n) p t x
  · exact fun n p v x a U => h.invariant (φ n) p v x a U
  · intro v
    obtain ⟨stencil,localLaw⟩ := h.localSupport v
    exact ⟨stencil,fun n p => localLaw (φ n) p⟩

theorem smear_eq {g : GaugeGroup} (C : WilsonFamily g) (φ : ℕ → ℕ) (sm : StrictMono φ)
    {k : ℕ} (N p : ℕ) (v : Fin k → C.Token) (t : WilsonFamily.SeparatedTest k) :
    (meshSubsequence C φ sm).smear N p v t = C.smear (φ N) p v t := rfl

end W9061591.WilsonReindex
