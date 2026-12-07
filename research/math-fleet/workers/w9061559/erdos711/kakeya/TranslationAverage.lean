prelude
import Init.Data.Nat.Div.Basic
import Init.Omega

namespace Kakeya711.Translation

/-- Sum f(0)+...+f(n−1). -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem totalCongr (f g : Nat → Nat) (n : Nat) :
    (∀ i, i<n → f i=g i) → total f n = total g n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem totalZero (n : Nat) : total (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem totalOne (n : Nat) : total (fun _ => 1) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem totalAdd (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

private theorem exchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun t => total (fun i => f i t) m) n := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ m ih =>
    change total (fun i => total (f i) n) m + total (f m) n =
      total (fun t => total (fun i => f i t) m + f m t) n
    rw [totalAdd,ih]

private theorem totalBound (f : Nat → Nat) (n c : Nat) :
    (∀ i, i<n → f i≤c) → total f n≤n*c := by
  induction n with
  | zero => intro _; simp [total]
  | succ n ih =>
    intro h
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem shift (f : Nat → Nat) (n : Nat) :
    total (fun i => f (i+1)) n+f 0 = total f n + f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

private theorem rotate (f : Nat → Nat) (q a : Nat) :
    total (fun t => f ((a+t)%q)) q = total (fun t => f (t%q)) q := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := shift (fun t => f ((a+t)%q)) q
    simp only [Nat.add_zero,Nat.add_mod_right] at h
    have step := Nat.add_right_cancel h
    simpa only [Nat.succ_add,Nat.add_succ] using step.trans ih

private theorem cutoff (q r : Nat) : r≤q →
    total (fun i => if i<r then 1 else 0) q = r := by
  induction q generalizing r with
  | zero =>
    intro hr
    have hz : r=0 := by omega
    subst r
    rfl
  | succ q ih =>
    intro hr
    by_cases h : r≤q
    · simp only [total,ih r h,if_neg (Nat.not_lt_of_ge h),Nat.add_zero]
    · have eq : r=q+1 := by omega
      subst r
      have ones := totalCongr (fun i => if i<q+1 then 1 else 0) (fun _ => 1) q
        (fun i hi => if_pos (by omega))
      simp [total,ones,totalOne]

/-- A fixed anchor has exactly d favorable translations modulo H. -/
theorem favorable (H d a : Nat) (hd : d≤H) :
    total (fun t => if (a+t)%H<d then 1 else 0) H=d := by
  have rot := rotate (fun u => if u<d then 1 else 0) H a
  have red := totalCongr (fun t => if t%H<d then 1 else 0)
    (fun t => if t<d then 1 else 0) H (fun t ht => by rw [Nat.mod_eq_of_lt ht])
  exact rot.trans (red.trans (cutoff H d hd))

/-- If each translate retains at most M indices, their total width is ≤ H*M. -/
theorem weightedBound (H rows M : Nat) (d a : Nat → Nat)
    (width : ∀ i, i<rows → d i≤H)
    (capacity : ∀ t, t<H →
      total (fun i => if (a i+t)%H<d i then 1 else 0) rows ≤ M) :
    total d rows ≤ H*M := by
  let f (i t : Nat) := if (a i+t)%H<d i then 1 else 0
  have incidences := totalCongr (fun i => total (f i) H) d rows
    (fun i hi => favorable H (d i) (a i) (width i hi))
  exact Nat.le_trans (Nat.le_of_eq (incidences.symm.trans (exchange f rows H)))
    (totalBound (fun t => total (fun i => f i t) rows) H M capacity)

private theorem totalMul (f : Nat → Nat) (c n : Nat) :
    total (fun i => f i*c) n = total f n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.add_mul]

/-- Two-stage affine averaging. Each row occurs for exactly s multipliers.
Once its multiplier is active, its anchor is retained for exactly d(i)
translations. Capacity M at every multiplier/translation bounds the
weighted incidence numerator. In the prime-field application L=q−1, H=q,
the group incidence count s=|D|, and M=ceil(h/q)*|A|. -/
theorem affineWeightedBound (L H rows s M : Nat) (d : Nat → Nat)
    (active : Nat → Nat → Bool) (anchor : Nat → Nat → Nat)
    (width : ∀ i, i<rows → d i≤H)
    (frequency : ∀ i, i<rows → total (fun l => if active i l then 1 else 0) L=s)
    (capacity : ∀ l, l<L → ∀ t, t<H → total (fun i =>
      if (anchor i l+t)%H < (if active i l then 1 else 0)*d i then 1 else 0) rows ≤ M) :
    total d rows*s ≤ L*(H*M) := by
  let w (l i : Nat) := (if active i l then 1 else 0)*d i
  have perMultiplier : ∀ l, l<L → total (w l) rows≤H*M := by
    intro l hl
    apply weightedBound H rows M (w l) (fun i => anchor i l)
    · intro i hi
      cases ha : active i l <;> simp [w,ha,width i hi]
    · exact capacity l hl
  have perRow : ∀ i, i<rows → total (fun l => w l i) L=d i*s := by
    intro i hi
    change total (fun l => (if active i l then 1 else 0)*d i) L = d i*s
    rw [totalMul,frequency i hi,Nat.mul_comm]
  calc
    total d rows*s = total (fun i => d i*s) rows := (totalMul d s rows).symm
    _ = total (fun i => total (fun l => w l i) L) rows := (totalCongr _ _ rows perRow).symm
    _ = total (fun l => total (w l) rows) L := (exchange w L rows).symm
    _ ≤ L*(H*M) := totalBound _ _ _ perMultiplier

end Kakeya711.Translation

#print axioms Kakeya711.Translation.favorable
#print axioms Kakeya711.Translation.weightedBound

#print axioms Kakeya711.Translation.affineWeightedBound
