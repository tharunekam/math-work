import FrontierChecks
namespace PentominoOrdinaryFrontier

def span (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => span start n && block (start+n)

theorem span_index {start i length : Nat} (ok : span start length=true) (lt : i<length) :
    block (start+i)=true := by
  induction length with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp ok
    by_cases eq : i=n
    · simpa only [eq] using h.2
    · exact ih h.1 (by omega)

def spans : Nat → Bool
  | 0 => true
  | n+1 => spans n && span (16*n) 16

theorem spans_index {i length : Nat} (ok : spans length=true) (lt : i<length) :
    span (16*i) 16=true := by
  induction length with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp ok
    by_cases eq : i=n
    · simpa only [eq] using h.2
    · exact ih h.1 (by omega)

end PentominoOrdinaryFrontier
