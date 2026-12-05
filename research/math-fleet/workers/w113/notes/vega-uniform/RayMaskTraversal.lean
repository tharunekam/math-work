import RayMaskBits
import RayPolicyCoverage

namespace VegaRayPolicies.MaskTraversal
open MaskBits

def marked (p : Nat) (full : Nat → Bool) (i : Nat) : Bool :=
  match Nat.beq i p, full i with
  | false, true => true
  | _, _ => false

def ending (p : Nat) (full : Nat → Bool) : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => if marked p full n then ending p full n (m+2^n) else ending p full n m

/-- The descent preserves every old bit and adds exactly the chosen lower bits. -/
theorem ending_bit (p : Nat) (full : Nat → Bool) (n m j : Nat) (high : 2^n ∣ m) :
    VegaC00Primitive.bit (ending p full n m) j =
      (VegaC00Primitive.bit m j || (decide (j<n) && marked p full j)) := by
  induction n generalizing m with
  | zero => simp [ending]
  | succ n ih =>
    by_cases eq : j=n
    · subst j
      cases h : marked p full n <;>
        simp [ending,h,ih m (keep_divisible m n high),
          ih (m+2^n) (insert_divisible m n high),insert_bits m n n high]
    · have ne : n≠j := Ne.symm eq
      have order : j<n+1 ↔ j<n :=
        ⟨fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).resolve_right eq,
         Nat.lt_succ_of_lt⟩
      cases h : marked p full n <;>
        simp [ending,h,ih m (keep_divisible m n high),
          ih (m+2^n) (insert_divisible m n high),insert_bits m n j high,ne,order]

private theorem beq_false {j p : Nat} (h : j≠p) : Nat.beq j p = false := by
  cases eq : Nat.beq j p with
  | false => rfl
  | true => exact (h (Nat.eq_of_beq_eq_true eq)).elim

theorem original_flags (p : Fin 13) (flags : Fin 13 → Bool) (hp : flags p=false) (i : Fin 13) :
    VegaC00Primitive.bit (ending p.val (extendFlags flags) 13 0) i.val = flags i := by
  rw [ending_bit _ _ _ _ _ (Nat.dvd_zero _)]
  have clear : VegaC00Primitive.bit 0 i.val = false := (primitive_bit _ _).trans (Nat.zero_testBit _)
  simp only [clear,Bool.false_or,decide_eq_true i.isLt,Bool.true_and]
  by_cases eq : i=p
  · subst i
    simp [marked,Nat.beq_refl,hp]
  · have ne : i.val≠p.val := fun v => eq (Fin.ext v)
    cases h : flags i <;> simp [marked,beq_false ne,extendFlags,i.isLt,h]

/-- Any statistics satisfying the single physical insertion law give exactly the
state of the full-set descent. No statistics are recomputed by this theorem. -/
theorem follow_statistics (p : Nat) (full : Nat → Bool) (bound : Nat) (stats : Nat → Counts)
    (step : ∀ i m, i<bound → i≠p → 2^(i+1) ∣ m →
      stats (m+2^i) = insert (stats m) p i m)
    (n m : Nat) (hn : n≤bound) (high : 2^n ∣ m) :
    follow p full n m (stats m) = stats (ending p full n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have hn' := Nat.le_trans (Nat.le_succ n) hn
    have smaller : n<bound := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
    cases skip : Nat.beq n p with
    | true =>
      cases h : full n <;> simpa only [follow,ending,marked,skip,h,if_false,Bool.false_eq_true]
        using ih m hn' (keep_divisible m n high)
    | false =>
      have ne : n≠p := by intro he; subst p; simp [Nat.beq_refl] at skip
      cases h : full n with
      | false => simpa only [follow,ending,marked,skip,h,if_false,Bool.false_eq_true]
          using ih m hn' (keep_divisible m n high)
      | true =>
        simp only [follow,ending,marked,skip,h,if_true]
        rw [← step n m smaller ne high]
        exact ih (m+2^n) hn' (insert_divisible m n high)

end VegaRayPolicies.MaskTraversal
#print axioms VegaRayPolicies.MaskTraversal.original_flags
#print axioms VegaRayPolicies.MaskTraversal.follow_statistics
