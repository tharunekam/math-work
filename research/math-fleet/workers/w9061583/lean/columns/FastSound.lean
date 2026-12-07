module
prelude
public import FastScanData
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.TakeDrop

@[expose] public section
namespace Erdos28.H4Certificate

theorem scan_sound (fa : Feature) (ws : List Int) (fs : List Feature) (ls : List Int)
    (i : Nat) (ok : scan fa ws fs ls = true) (hi : i < ws.length) :
    dot fa ((fs[i]?).getD zeroFeature) ≤ 10000 * (((ws[i]?).getD 0) - 101900 -
      ((ls[i]?).getD 0) + 8) := by
  induction ws generalizing fs ls i with
  | nil => simp at hi
  | cons w ws ih =>
    cases fs with
    | nil => simp [scan] at ok
    | cons f fs =>
      cases ls with
      | nil => simp [scan] at ok
      | cons l ls =>
        simp only [scan, Bool.and_eq_true] at ok
        cases i with
        | zero => exact of_decide_eq_true ok.1
        | succ i =>
          exact ih fs ls i ok.2 (by simp only [List.length_cons] at hi; omega)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem fast_row_sound (a b : Nat) (ha : a < 329) (hba : b ≤ a)
    (ok : fastRow a = true) :
    dot ((realFeatures[a]?).getD zeroFeature) ((realFeatures[b]?).getD zeroFeature) ≤
       10000 * (((realWeights[a-b]?).getD 0) - 101900 - ((realPhases[a+b]?).getD 0) + 8) := by
  have lengthW : realWeights.length = 329 := rfl
  have lengthT : (realWeights.take (a+1)).length = a+1 :=
    List.length_take_of_le (by omega)
  have rev : ((realWeights.take (a+1)).reverse)[b]? = realWeights[a-b]? := by
    rw [List.getElem?_reverse' (j := a-b) (by omega)]
    apply List.getElem?_take_of_lt
    omega
  have hb : b < (realWeights.take (a+1)).reverse.length := by
    rw [List.length_reverse,lengthT]
    omega
  have v := scan_sound _ _ _ _ b ok hb
  rwa [rev,List.getElem?_drop] at v
#print axioms fast_row_sound
end Erdos28.H4Certificate
