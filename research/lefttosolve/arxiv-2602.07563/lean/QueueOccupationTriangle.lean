import QueueOccupationNormalization
import GhostTriangle

noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationTriangle
open WastlundQueueOccupationMoments WastlundQueueOccupationRow WastlundQueueOccupationNormalization

def mixed (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  F m n k z (i-1) d + ((d:ℂ)+1)*price n k i z*F m n k z i (d+1)

theorem beyond (m n k : ℕ) (z : ℂ) (i d : ℕ) (hd : i < d) : F m n k z i d=0 := by
  cases d with
  | zero => omega
  | succ l =>
    have hb : occupation i (l+1) (unscaled m n k z i) = 0 := by
      unfold occupation
      apply Finset.sum_eq_zero
      intro r hr
      have h := Finset.mem_range.mp hr
      simp [c, Nat.choose_eq_zero_of_lt (show r+1 < l+1 by omega)]
    simp only [F,hb,zero_div]

theorem base (m n k : ℕ) (z : ℂ) : F m n k z 0 0=1 := by
  simp [F,incoming,c,stages]

theorem emptyLevel (m n k : ℕ) (z : ℂ) (i : ℕ) (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    F m n k z (i+1) 0 = mixed m n k z (i+1) 0 := by
  let nu := m-(i+1)
  let t := price n k (i+1) z
  let u := unscaled m n k z (i+1)
  let e := stages m n k z i
  have h := totalBalance (i+1) (nu:ℂ) t e u
    (fun r hr => stageFlow hk hm hn hi hr hz) (outside le_rfl _ _ _)
  change incoming (i+1+1) 0 (endpoint nu u) = _
  rw [endpointMoment]
  simp only [mixed,Nat.add_sub_cancel]
  change (c 0 0)*u 0+(nu:ℂ)*occupation (i+1) 0 u =
    incoming (i+1) 0 e + ((0:ℂ)+1)*t*(occupation (i+1) 1 u / rising nu 0)
  simp only [c,Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,rising,div_one]
  linear_combination h

theorem top (m n k : ℕ) (z : ℂ) (i : ℕ) :
    mixed m n k z (i+1) (i+1)=0 := by
  unfold mixed
  rw [show i+1-1=i by omega, beyond _ _ _ _ i (i+1) (by omega),
    beyond _ _ _ _ (i+1) (i+1+1) (by omega)]
  ring

theorem rateBalance (m n k : ℕ) (z : ℂ) (i d : ℕ) (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((m-(i+1)+(d+1):ℕ):ℂ)*F m n k z (i+1) (d+1) =
      mixed m n k z (i+1) d + ((m-(i+1)+(d+1):ℕ):ℂ)*mixed m n k z (i+1) (d+1) := by
  have hp := positive m n k z i d hk hm hn hi hz
  dsimp only at hp
  simp only [mixed,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination hp

theorem column (m n k : ℕ) (z : ℂ) (i d : ℕ) (hi : 0 < i) :
    ((n-k+i:ℕ):ℂ)*mixed m n k z i d =
      ((n-k+i:ℕ):ℂ)*F m n k z (i-1) d+
      ((d+1:ℕ):ℂ)*z*F m n k z i (d+1) := by
  have hh : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  unfold mixed price
  simp only [Nat.cast_add d, Nat.cast_one]
  field_simp [hh] <;> ring

theorem evaluate_eq_total {m n k : ℕ} {z : ℂ}
    (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundTriangleEvaluator.evaluate m n k z k k = incoming (k+1) 0 (stages m n k z k) := by
  have hr (i : ℕ) (h₁ : 1 ≤ i) (hi : i ≤ k) (d : ℕ) (hd : 0 < d) (_ : d ≤ i) :
      ((m-i+d:ℕ):ℂ)*F m n k z i d =
        mixed m n k z i (d-1) + ((m-i+d:ℕ):ℂ)*mixed m n k z i d := by
    cases i with
    | zero => omega
    | succ r =>
      cases d with
      | zero => omega
      | succ l => simpa only [Nat.add_sub_cancel] using rateBalance m n k z r l hk hm hn hi hz
  obtain ⟨L,h₀,hoff,hdiag,hend⟩ := WastlundGhostTriangle.assemble k m n hm z
    (F m n k z) (mixed m n k z) (base m n k z)
    (fun i h₁ hi => by cases i with
      | zero => omega
      | succ r => exact emptyLevel m n k z r hk hm hn hi hz)
    (fun i h₁ _ => by cases i with
      | zero => omega
      | succ r => exact top m n k z r)
    hr (fun i h₁ _ d _ => column m n k z i d h₁)
  exact (WastlundTriangleEvaluator.agrees hk hm hn z hz L h₀ hoff hdiag k le_rfl k le_rfl).trans hend

end WastlundQueueOccupationTriangle
