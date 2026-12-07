import ShortRank

namespace A257926Finite.Legendre.FoldRank

/-- Ordinary finite addition. None means that a bounded lower layer needs another cutoff. -/
def collect (f : ℕ → Option ℕ) (s : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n+1 =>
    match f (s+n), collect f s n with
    | some v, some u => some (u+v)
    | _, _ => none

def sumRange (g : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumRange g s n + g (s+n)

theorem collect_sound {f : ℕ → Option ℕ} {g : ℕ → ℕ} {s n v : ℕ}
    (ok : ∀ j, s ≤ j → j < s+n → ∀ w, f j = some w → g j = w)
    (h : collect f s n = some v) : sumRange g s n = v := by
  induction n generalizing v with
  | zero => simpa [collect,sumRange] using h
  | succ n ih =>
    cases he : f (s+n) with
    | none => simp [collect,he] at h
    | some u =>
      cases hs : collect f s n with
      | none => simp [collect,he,hs] at h
      | some w =>
        have hv : w+u=v := by simpa [collect,he,hs] using h
        have hw := ih (fun j hj hl z h => ok j hj (by omega) z h) hs
        have hu := ok (s+n) (by omega) (by omega) u he
        change sumRange g s n + g (s+n) = v
        rwa [hw,hu]

theorem sum_join (g : ℕ → ℕ) (s m n : ℕ) :
    sumRange g s (m+n) = sumRange g s m + sumRange g (s+m) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange g s (m+n) + g (s+(m+n)) =
      sumRange g s m + (sumRange g (s+m) n + g ((s+m)+n))
    simp only [ih,Nat.add_assoc]

noncomputable def child (x j : ℕ) : ℕ := phi (x/cutoff (j+1)) (cutoff j)

theorem telescope (x a : ℕ) (ha : a ≤ 1867) :
    wheel x = phi x (cutoff a) + sumRange (child x) 0 a := by
  induction a with
  | zero => simpa [sumRange] using wheel_correct x
  | succ a ih =>
    have hp := phi_step (cutoff_next a (by omega)) x
    have prev := ih (by omega)
    change wheel x = phi x (cutoff (a+1)) + (sumRange (child x) 0 a + child x (0+a))
    unfold child
    rw [Nat.zero_add]
    change wheel x = phi x (cutoff (a+1)) +
      (sumRange (child x) 0 a + phi (x/cutoff (a+1)) (cutoff a))
    omega

/-- Each layer sums over a strictly smaller cutoff, with a fixed maximum of three layers
in the concrete certificate. The last layer must close every residual input directly. -/
def eval (small : ℕ → ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, a, x => Machine.fixedTerminal small a x
  | d+1, a, x =>
    match Machine.fixedTerminal small a x with
    | some v => some v
    | none =>
      match collect (fun j => eval small d j (x/cutoff (j+1))) 0 a with
      | none => none
      | some v => some (wheel x-v)

theorem eval_sound {small : ℕ → ℕ} (fs : Machine.Facts small) (depth : ℕ)
    {a x v : ℕ} (ha : a < 1868) (hx : x < Machine.xBound)
    (h : eval small depth a x = some v) : phi x (cutoff a) = v := by
  induction depth generalizing a x v with
  | zero => exact Machine.fixedTerminal_spec fs ha hx h
  | succ d ih =>
    cases ht : Machine.fixedTerminal small a x with
    | some t =>
      have he : t=v := by simpa [eval,ht] using h
      exact (Machine.fixedTerminal_spec fs ha hx ht).trans he
    | none =>
      cases hc : collect (fun j => eval small d j (x/cutoff (j+1))) 0 a with
      | none => simp [eval,ht,hc] at h
      | some t =>
        have he : wheel x-t=v := by simpa [eval,ht,hc] using h
        have hg : sumRange (child x) 0 a = t := collect_sound
          (fun j _ hj w hw => ih (by omega) (lt_of_le_of_lt (Nat.div_le_self x _) hx) hw) hc
        have hp := telescope x a (by omega)
        omega

abbrev Packet (x s n v : ℕ) := sumRange (child x) s n = v

theorem tested {x s n v : ℕ} (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
    collect (fun j => eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) : Packet x s n v := by
  obtain ⟨hx,hi,h⟩ := h
  have fs : Machine.Facts ShortPi.inclusive := by
    rw [show ShortPi.inclusive = fixedCellPi from funext ShortPi.correct]
    exact fixedCellFacts
  exact collect_sound (fun j hs hj w he => eval_sound fs 3 (by omega)
    (lt_of_le_of_lt (Nat.div_le_self x _) hx) he) h

theorem combine {x s m n u v : ℕ} (hl : Packet x s m u) (hr : Packet x (s+m) n v) :
    Packet x s (m+n) (u+v) := by
  unfold Packet at *
  rw [sum_join,hl,hr]

open OMA.S_oeis_a257926

theorem ranked (a x rank total : ℕ) (hp : x.Prime) (hb : WithinTable a x)
    (h : Packet x 0 a total) (num : wheel x-total+(a+5)-1=rank) : prime rank = x := by
  obtain ⟨ha,hx,hd,hsq,hlimit⟩ := hb
  have sum := telescope x a ha.le
  have hv : phi x (cutoff a) = wheel x-total := by unfold Packet at h; omega
  have hnxt := cutoff_next a ha
  have hcut : ∀ q : ℕ, q.Prime → cutoff a < q → x < q^2 := by
    intro q hq hdq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left (hnxt.minimal q hq hdq) 2)
  have cnt := phi_cut hx hd hcut
  rw [cutoff_rank a (by omega),hv] at cnt
  have hc : x.primeCounting = rank := by omega
  change Nat.count Nat.Prime (x+1) = rank at hc
  rw [Nat.count_succ, if_pos hp] at hc
  exact prime_at_of_count hp (by omega)

end A257926Finite.Legendre.FoldRank
