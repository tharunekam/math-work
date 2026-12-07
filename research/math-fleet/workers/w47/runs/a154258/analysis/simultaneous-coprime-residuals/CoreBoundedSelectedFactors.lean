module

prelude
public import CoreDivisorAvoidance
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

/-- The parity, strict positivity, and shift bound used by the finite census. -/
abbrev AllowedIn (n B h : Nat) : Prop :=
  Eligible h ∧ h ≤ B ∧ 3 ≤ n-h ∧ (n-h)%2 = 1

def AvoidsWithin (m n B : Nat) : Prop :=
  ∀ d : Fin m → Nat, (∀ i, 1 < d i) →
    ∃ h, AllowedIn n B h ∧ ∀ i, ¬d i ∣ n-h

theorem avoidsWithin_down {j m n B : Nat} (le : j ≤ m)
    (avoid : AvoidsWithin m n B) : AvoidsWithin j n B := by
  intro d big
  let padded (i : Fin m) := if hi : i.val < j then d ⟨i.val, hi⟩ else 2
  have valid (i : Fin m) : 1 < padded i := by
    rcases Classical.em (i.val < j) with h | h
    · simpa only [padded, dif_pos h] using big ⟨i.val,h⟩
    · simp only [padded, dif_neg h]
      decide
  obtain ⟨h, good, free⟩ := avoid padded valid
  refine ⟨h, good, fun i => ?_⟩
  have p := free (⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩ : Fin m)
  simpa only [padded, dif_pos i.isLt] using p

theorem avoidsWithin_of_avoids {m n B : Nat} (bound : n ≤ B+3)
    (avoid : Avoids m n) : AvoidsWithin m n B := by
  intro d big
  obtain ⟨h, eligible, size, odd, free⟩ := avoid d big
  exact ⟨h, ⟨eligible, by omega, size, odd⟩, free⟩

/-- Choosing one nontrivial divisor of each allowed residual gives at least m+1
different values if every proposed family of m divisors misses a residual. -/
theorem selected_factors_within {m n B : Nat} (avoid : AvoidsWithin m n B)
    (factor : Nat → Nat)
    (proper : ∀ h, AllowedIn n B h → 1 < factor h ∧ factor h ∣ n-h) :
    ∃ w : Fin (m+1) → Nat, (∀ i, AllowedIn n B (w i)) ∧
      ∀ i j, factor (w i) = factor (w j) → i=j := by
  induction m with
  | zero =>
    obtain ⟨h,good,_⟩ := avoid (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    refine ⟨fun _ => h,fun _ => good,?_⟩
    intro i j _
    apply Fin.eq_of_val_eq
    have si := i.isLt
    have sj := j.isLt
    omega
  | succ m ih =>
    obtain ⟨w,good,injective⟩ := ih (avoidsWithin_down (Nat.le_succ _) avoid)
    let d (i : Fin (m+1)) := factor (w i)
    have big (i : Fin (m+1)) : 1 < d i := (proper _ (good i)).1
    obtain ⟨h,valid,free⟩ := avoid d big
    have fresh (i : Fin (m+1)) : factor (w i) ≠ factor h := by
      intro eq
      apply free i
      change factor (w i) ∣ n-h
      rw [eq]
      exact (proper _ valid).2
    let w' (i : Fin (m+1+1)) := if hi : i.val < m+1 then w ⟨i.val,hi⟩ else h
    refine ⟨w',?_,?_⟩
    · intro i
      rcases Classical.em (i.val < m+1) with hi | hi
      · simpa only [w',dif_pos hi] using good ⟨i.val,hi⟩
      · simpa only [w',dif_neg hi] using valid
    · intro i j eq
      apply Fin.eq_of_val_eq
      rcases Classical.em (i.val < m+1) with si | si <;> rcases Classical.em (j.val < m+1) with sj | sj
      · simp only [w',dif_pos si,dif_pos sj] at eq
        exact congrArg (fun u : Fin (m+1) => u.val) (injective _ _ eq)
      · simp only [w',dif_pos si,dif_neg sj] at eq
        exact False.elim (fresh _ eq)
      · simp only [w',dif_neg si,dif_pos sj] at eq
        exact False.elim (fresh _ eq.symm)
      · have a := i.isLt
        have b := j.isLt
        omega

#print axioms selected_factors_within
end A154258.ResidueCertificate.Core
