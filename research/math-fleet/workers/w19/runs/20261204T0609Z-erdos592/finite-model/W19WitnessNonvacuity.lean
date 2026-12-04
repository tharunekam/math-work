/- SPDX-License-Identifier: Apache-2.0 -/
import W19Erdos592HalfGraph
import W19ClassBNegative
import W19FourBlockNegative

namespace W19WitnessNonvacuity
open Ordinal W19OrdinalFrontier W19InducedHalfGraph
universe u

/-- A single triangle-free graph on the canonical carrier of the stated
omega-power, with an induced infinite ladder in each full suborder. -/
def Witness (β : Ordinal.{u}) : Prop :=
  ∃ G : SimpleGraph (ω^β).ToType,G.CliqueFree 3 ∧
    ∀ S : Set (ω^β).ToType,typeLT S=ω^β → Nonempty (ladder ↪g G.induce S)

theorem classB (β : Ordinal.{u}) (hc : β.card≤Cardinal.aleph0) (h : ClassB β) :
    Witness β :=
  (W19Erdos592HalfGraph.failure_iff β hc).mp
    (W19ClassBNegative.countable_ClassB_negative β hc h)

theorem classE (β : Ordinal.{u}) (hc : β.card≤Cardinal.aleph0) (h : ClassE β) :
    Witness β :=
  (W19Erdos592HalfGraph.failure_iff β hc).mp
    (W19FourBlockNegative.countable_ClassE_negative β hc h)

theorem atThree : Witness (3 : Ordinal.{u}) :=
  classB _ (by simp) (nat_mem_ClassB (n:=3) le_rfl)

theorem atOmegaFour : Witness ((ω : Ordinal.{u})^(4 : Ordinal.{u})) :=
  classE _ ((countable_omega_power_iff _).mpr (by simp)) omega_pow_four_mem_ClassE
end W19WitnessNonvacuity
