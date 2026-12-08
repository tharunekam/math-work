import WitegRegisteredLive
import WitegSixHoleElimination
import WitegSurvivorHeight
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

namespace WitegRegisteredH3Candidate
open WitegForest WitegGenuineDispatch WitegDispatchElimination

/-- The remaining finite computation, stated directly on the literal forest
dispatcher. The exponent can be chosen independently at each rejected prime. -/
def RejectedSearches : Prop :=
  ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
    WitegMaskTables.kept w = false →
    ∃ e : ℕ, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0)

/-- Candidate conditional reduction to the upstream registered proposition.
The finite witness `RejectedSearches` and kernel replay of this binding
are required before this can enter a final proof. -/
theorem registered_of_rejected_searches (closed : RejectedSearches) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro n w z s inputs lo large residue binary multiple height divisor
  obtain ⟨unit,rep,wlo,whi,zlo,forced,small⟩ := inputs
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  cases keptEq : WitegMaskTables.kept w with
  | true =>
    exact WitegSurvivorHeight.registered_survivor lo whi wp height divisor keptEq
  | false =>
    exfalso
    obtain ⟨e,he,search⟩ := closed w lo whi wp
      (WitegBoundedPrimeRank.residue_of_height (by omega) height divisor) keptEq
    have floor : 2^e ≤ z := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans large
    have hn : n≠0 := unit.2.ne'
    obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
    have powerw : 2≤n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
    have exponentW : 32≤n.factorization w := Nat.le_of_dvd (by omega) multiple
    have exponentZ : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
    have exponent2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    let stripped := fun p => OrdinaryProduct.strip w z (p+1)
    have root (mode : Mode) :
        ∃ ps, Live (makeConfig w e mode) z
          ((2^n.factorization 2+1)*(w^n.factorization w+1)*(z^n.factorization z+1))
          (2^n.factorization 2*w^n.factorization w*z^n.factorization z) stripped rootState ps :=
      ⟨WitegRegisteredStart.pending n w z,
        WitegRegisteredLive.initial (makeConfig w e mode) rfl unit rep wlo whi zlo forced small binary⟩
    rcases search with ordinary | holes
    · exact WitegDispatchElimination.ordinary (stripped:=stripped) ordinary floor
        exponent2 exponentW exponentZ (root .ordinary)
    · exact WitegDispatchElimination.sixHoles (stripped:=stripped) holes floor residue
        exponent2 exponentW exponentZ (root .sixHoles)

#print axioms registered_of_rejected_searches
end WitegRegisteredH3Candidate
