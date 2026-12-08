module
prelude
public import CapValue
public import HeaderFixedCases
@[expose] public section
namespace WitegPruneArithmetic
theorem price_terminal_value {h : Header} {levels : List Level} {l : Level}
    (hc : checkHeader h = true) (ok : levels.all (checkLevel h) = true)
    (hl : l ∈ levels) :
    l.price.value = terminalProduct (2^l.exponent) h.terminals h.baseTail.value := by
  obtain ⟨pp,x⟩ := price_eqv ok hl
  obtain ⟨hb,terms,_⟩ := header_positive hc
  have pos : 0<(terminalPrice h (2^l.exponent)).den := term_den
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2)
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp terms t ht))
  exact (Ratio.value_eqv (of_decide_eq_true (Bool.and_eq_true_iff.mp pp).2) pos x).trans
    (term_val _ _ _)
end WitegPruneArithmetic
