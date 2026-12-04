import Mathlib

/- Assemble after StateSemantics, TerminalWindow and TerminalWindowErase. -/
open scoped BigOperators

namespace FleetCertificate

/-- Erase every selected support element of a prefix at once. The executable
    token list is verified by its product and provenance conditions. -/
noncomputable def Witness.eraseWindow {s : State} (w : Witness s) (T : ℕ) (tokens : List ℕ)
    (large : 3 < T) (small : T ≤ w.reserved)
    (spend : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (origin : ∀ q ∈ tokens, q ∈ s.tokens ∨ q ∈ w.support)
    (accounted : s.budget * (∏ r ∈ FleetTerminalWindow.window w.support T, r) =
      FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) * tokens.prod) :
    Witness ⟨tokens, s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T), T⟩ := by
  classical
  let E := FleetTerminalWindow.window w.support T
  have sub : E ⊆ w.support := fun _ h => (FleetTerminalWindow.window_mem.mp h).1
  have hz : w.reserved ∉ E :=
    fun h => (not_lt.mpr small) (FleetTerminalWindow.window_mem.mp h).2
  refine {
    p := w.p
    support := w.support \ E
    reserved := w.reserved
    p_prime := w.p_prime
    p_large := w.p_large
    exponent_small := spend
    lower_large := large
    token_primes := ?_
    support_primes := ?_
    reserved_mem := Finset.mem_sdiff.mpr ⟨w.reserved_mem, hz⟩
    reserved_large := w.reserved_large
    seed_three := w.seed_three
    reserve_three := w.reserve_three
    unique_parent := ?_
    balance := ?_
  }
  · intro q hq
    rcases origin q hq with h | h
    · exact w.token_primes q h
    · exact (w.support_primes q h).1
  · intro r hr
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hr
    refine ⟨(w.support_primes r member).1, le_of_not_gt ?_⟩
    intro less
    exact outside (FleetTerminalWindow.window_mem.mpr ⟨member, less⟩)
  · intro q hq i hi j hj
    exact w.unique_parent q (Finset.mem_sdiff.mp hq).1 i
      (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1
  · exact FleetTerminalWindow.erase_window_balance w.support E sub w.p s.exponent
      s.budget tokens.prod (spend.trans w.p_large) accounted w.balance

end FleetCertificate
