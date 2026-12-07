module
prelude
public import FiveData
@[expose] public section
namespace Erdos28.FiveRows

noncomputable def unsignedWeight (h : Nat) := (reversedWeights >>> (25*(328-h))) % 33554432
noncomputable def unsignedPhase (s : Nat) := (phases >>> (25*s)) % 33554432

theorem scan_at (p z w l : Nat) (n : Nat) (rs : List Row)
    (ok : scan p z n rs w l = true) (b : Nat) (hb : b < n) :
    digit p ((rs[b]?).getD emptyRow).q + ((l >>> (25*b))%33554432) + 94354791 ≤
      ((w >>> (25*b))%33554432) + z + ((rs[b]?).getD emptyRow).csum + 16777216 := by
  induction n generalizing rs w l b with
  | zero => omega
  | succ n ih =>
    cases rs with
    | nil => simp [scan] at ok
    | cons r rs =>
      simp only [scan, Bool.and_eq_true] at ok
      cases b with
      | zero => exact of_decide_eq_true ok.1
      | succ b =>
        have u := ih (w >>> 25) (l >>> 25) rs ok.2 b (by omega)
        have e : 25*(b+1) = 25+25*b := by omega
        simpa only [e,Nat.shiftRight_add,List.getElem?_cons_succ] using u

theorem packed_pair (a b : Nat) (ha : a < 329) (hb : b ≤ a)
    (ok : validRow a = true) :
    digit (atRow a).p (atRow b).q + unsignedPhase (a+b) + 94354791 ≤
      unsignedWeight (a-b) + (atRow a).csum + (atRow b).csum + 16777216 := by
  have u := scan_at (atRow a).p (atRow a).csum (weightStream a) (phaseStream a)
    (a+1) entries ok b (by omega)
  unfold weightStream phaseStream at u
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add] at u
  have ew : 25*(328-a)+25*b=25*(328-(a-b)) := by omega
  have el : 25*a+25*b=25*(a+b) := by omega
  rw [ew,el] at u
  exact u

#print axioms packed_pair
end Erdos28.FiveRows
