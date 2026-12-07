import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! A certified finite list can replace the registered dyadic supplier scan. -/

-- Credit: @tharunekam. The reference supplier enumeration is due to @astandrik.
namespace Prefix991.SupplierRows

noncomputable section

open private FastSharp.keepLit FastSharp.emitW FastSharp.jump TernaryCheck.Cand from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev Cand := Nat × List Nat × Nat

private def powers : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w :: powers n (2*w)

private def put (D N : Nat) (g : List Nat) (e : Nat) (acc : List Cand) (w : Nat) : List Cand :=
  if D+1 < w ∧ w ≤ N+1 ∧ FastSharp.keepLit (w-1) = true then (w-1,g,e)::acc else acc

private def direct (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    if N+1 < w then acc else direct D N g e f (2*w) (put D N g e acc w)

private theorem fast_eq_direct (D N : Nat) (g : List Nat) (e : Nat) :
    ∀ f w acc, FastSharp.emitW D N g e f w acc = direct D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rfl
  | succ f ih =>
    intro w acc
    change (Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (FastSharp.emitW D N g e f (2*w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w-1,g,e)::acc) (FastSharp.keepLit (w-1))))
        (FastSharp.emitW D N g e f (2*w) acc) (Nat.ble w (D+1)))
      acc (Nat.blt (N+1) w)) = _
    simp only [ih, direct]
    by_cases hn : N+1 < w
    · have h : Nat.blt (N+1) w = true := by simpa using hn
      simp [h, hn]
    · have h : Nat.blt (N+1) w = false := by
        cases hb : Nat.blt (N+1) w with
        | false => rfl
        | true => exact False.elim (hn (Nat.blt_eq.mp hb))
      by_cases hd : w ≤ D+1
      · have d : Nat.ble w (D+1) = true := by simpa using hd
        simp [h, hn, d, put, Nat.not_lt.mpr hd]
      · have d : Nat.ble w (D+1) = false := by
          cases hb : Nat.ble w (D+1) with
          | false => rfl
          | true => exact False.elim (hd (Nat.le_of_ble_eq_true hb))
        have hp : D+1 < w := by omega
        cases keep : FastSharp.keepLit (w-1) <;> simp [h, hn, d, put, keep, hp, Nat.le_of_not_gt hn]

private theorem fold_above (D N : Nat) (g : List Nat) (e : Nat) (c w : Nat)
    (h : N+1 < w) (acc : List Cand) : (powers c w).foldl (put D N g e) acc = acc := by
  induction c generalizing w acc with
  | zero => rfl
  | succ c ih =>
    simp only [powers, List.foldl_cons]
    rw [ih (2*w) (by omega)]
    simp [put, Nat.not_le.mpr h]

private theorem direct_above (D N : Nat) (g : List Nat) (e f w : Nat) (h : N+1 < w)
    (acc : List Cand) : direct D N g e f w acc = acc := by
  cases f <;> simp [direct, h]

private theorem direct_eq_fold (D N : Nat) (g : List Nat) (e c : Nat) :
    ∀ f w acc, N+1 < 2^f*w → N+1 < 2^c*w →
      direct D N g e f w acc = (powers c w).foldl (put D N g e) acc := by
  induction c with
  | zero =>
    intro f w acc _ hc
    have h : N+1 < w := by simpa using hc
    exact direct_above D N g e f w h acc
  | succ c ih =>
    intro f w acc hf hc
    cases f with
    | zero =>
      have h : N+1 < w := by simpa using hf
      exact (fold_above D N g e (c+1) w h acc).symm
    | succ f =>
      by_cases h : N+1 < w
      · rw [direct_above D N g e (f+1) w h acc, fold_above D N g e _ w h acc]
      · simp only [direct, if_neg h, powers, List.foldl_cons]
        exact ih f (2*w) _ (by simpa only [Nat.pow_succ, Nat.mul_assoc] using hf)
          (by simpa only [Nat.pow_succ, Nat.mul_assoc] using hc)

private theorem powers_append (a b w : Nat) :
    powers (a+b) w = powers a w ++ powers b (2^a*w) := by
  induction a generalizing w with
  | zero => simp [powers]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [powers, List.cons_append]
    rw [ih]
    simp only [Nat.pow_succ, Nat.mul_assoc]

private def clippedPut (start D N : Nat) (g : List Nat) (e : Nat)
    (acc : List Cand) (w : Nat) : List Cand :=
  if start ≤ w then put D N g e acc w else acc

private theorem fold_before (start D N : Nat) (g : List Nat) (e a w : Nat)
    (hw : 0 < w) (h : 2^a*w ≤ start) (acc : List Cand) :
    (powers a w).foldl (clippedPut start D N g e) acc = acc := by
  induction a generalizing w acc with
  | zero => rfl
  | succ a ih =>
    have hp : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    have htwo : 2*w ≤ 2^a*(2*w) := Nat.le_mul_of_pos_left _ hp
    have hlast : 2^a*(2*w) ≤ start := by simpa only [Nat.pow_succ, Nat.mul_assoc] using h
    have hnot : ¬ start ≤ w := by omega
    simp only [powers, List.foldl_cons, clippedPut, if_neg hnot]
    exact ih (2*w) (by omega) hlast acc

private theorem fold_after (start D N : Nat) (g : List Nat) (e a w : Nat)
    (h : start ≤ w) (acc : List Cand) :
    (powers a w).foldl (clippedPut start D N g e) acc =
      (powers a w).foldl (put D N g e) acc := by
  induction a generalizing w acc with
  | zero => rfl
  | succ a ih =>
    simp only [powers, List.foldl_cons, clippedPut, if_pos h]
    exact ih (2*w) (by omega) _

private theorem clip_from_power (D N : Nat) (g : List Nat) (e a c w f : Nat)
    (hw : 0 < w) (ha : a ≤ c) (hf : N+1 < 2^f*(2^a*w)) (hc : N+1 < 2^c*w)
    (acc : List Cand) :
    FastSharp.emitW D N g e f (2^a*w) acc =
      (powers c w).foldl (clippedPut (2^a*w) D N g e) acc := by
  have ht : a+(c-a) = c := by omega
  have htail : N+1 < 2^(c-a)*(2^a*w) := by
    have eq : 2^(c-a)*(2^a*w) = 2^c*w := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel ha]
    simpa only [eq] using hc
  rw [fast_eq_direct, direct_eq_fold D N g e (c-a) f _ acc hf htail]
  have hsplit : powers c w = powers a w ++ powers (c-a) (2^a*w) := by rw [← powers_append, ht]
  rw [hsplit, List.foldl_append, fold_before _ _ _ _ _ _ w hw (Nat.le_refl _) acc]
  exact (fold_after (2^a*w) D N g e _ _ (Nat.le_refl _) acc).symm

private def supported (w : Nat) : Bool := decide (w ≤ 2^88+1) && FastSharp.keepLit (w-1)

private def listedPut (start D N : Nat) (g : List Nat) (e : Nat)
    (acc : List Cand) (w : Nat) : List Cand :=
  if start ≤ w ∧ D+1 < w ∧ w ≤ N+1 then (w-1,g,e)::acc else acc

private theorem sparse_fold (start D N : Nat) (g : List Nat) (e : Nat) (hN : N ≤ 2^88)
    (ws : List Nat) (acc : List Cand) :
    (ws.filter supported).foldl (listedPut start D N g e) acc =
      ws.foldl (clippedPut start D N g e) acc := by
  rw [List.foldl_filter]
  apply congrArg (fun f : List Cand → Nat → List Cand => ws.foldl f acc)
  funext a w
  by_cases hn : w ≤ N+1
  · have hb : w ≤ 2^88+1 := by omega
    by_cases hs : start ≤ w <;> by_cases hd : D+1 < w <;> cases hk : FastSharp.keepLit (w-1) <;>
      simp [supported, listedPut, clippedPut, put, hs, hd, hn, hb, hk]
  · by_cases hs : start ≤ w <;> by_cases hd : D+1 < w <;> by_cases hb : w ≤ 2^88+1 <;>
      cases hk : FastSharp.keepLit (w-1) <;> simp [supported, listedPut, clippedPut, put, hs, hd, hn, hb, hk]

private def answers (m : Nat) : List Nat := (powers 89 (2*m)).filter supported

/-- Fold only the retained increasing supplier shifts, preserving the original prepend order. -/
private def useAnswers (ws : List Nat) (D N : Nat) (g : List Nat) (e m : Nat)
    (acc : List Cand) : List Cand :=
  let base := 2*m
  let a := Nat.log2 ((D+1)/base)
  let start := FastSharp.jump D base
  if 0<m ∧ N ≤ 2^88 ∧ a ≤ 89 ∧ 2^a*base = start then
    ws.foldl (listedPut start D N g e) acc
  else FastSharp.emitW D N g e (N+2) start acc

private theorem grow (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem useAnswers_eq (D N : Nat) (g : List Nat) (e m : Nat) (acc : List Cand)
    (ws : List Nat) (ok : answers m = ws) :
    useAnswers ws D N g e m acc = FastSharp.emitW D N g e (N+2) (FastSharp.jump D (2*m)) acc := by
  dsimp only [useAnswers]
  split
  · rename_i h
    obtain ⟨hm, hN, ha, hbase⟩ := h
    rw [← ok, answers, sparse_fold _ _ _ _ _ hN, ← hbase]
    apply Eq.symm
    apply clip_from_power
    · omega
    · exact ha
    · have hs : 0 < 2^(Nat.log2 ((D+1)/(2*m)))*(2*m) :=
        Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have hb : N+1 < 2^(N+2) := Nat.lt_trans (Nat.lt_succ_self (N+1)) (grow (N+2))
      exact Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ hs)
    · have hs := Nat.le_mul_of_pos_right (2^89) (show 0 < 2*m by omega)
      have hh : (2^88+1 : Nat) < 2^89 := by decide
      omega
  · rfl

end
end Prefix991.SupplierRows

#print axioms Prefix991.SupplierRows.useAnswers_eq
