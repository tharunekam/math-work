import FixedSound
import Check

namespace A257926Finite.Legendre.Machine

/-- A packed cell contains an output and a step limit. Terminal cells are implicit. -/
def fixedChild (small data : ℕ → ℕ) (x j : ℕ) : ℕ :=
  (fixedTerminal small j (x / cutoff (j+1))).getD (data j % xBound)

def checkedFixedChild (small data : ℕ → ℕ) (x j : ℕ) : Bool :=
  let y := x / cutoff (j+1)
  match fixedTerminal small j y with
  | some _ => true
  | none => decide (fixedRun small (data j / xBound) (initial j y) = data j % xBound)

theorem fixedChild_correct {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) {x j : ℕ}
    (hx : x < xBound) (hj : j < 1868) (h : checkedFixedChild small data x j = true) :
    fixedChild small data x j = phi (x / cutoff (j+1)) (cutoff j) := by
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  cases he : fixedTerminal small j (x / cutoff (j+1)) with
  | some v =>
    simpa [fixedChild, he] using (fixedTerminal_spec fs hj hy he).symm
  | none =>
    have hv : fixedRun small (data j / xBound) (initial j (x / cutoff (j+1))) =
        data j % xBound := by simpa [checkedFixedChild, he] using h
    have hval := Nat.mod_lt (data j) positive_xBound
    have hm : data j % xBound < modulus := by unfold modulus; unfold xBound at hval; omega
    simpa [fixedChild, he] using (fixed_accepted fs hj hy hm hv).symm

def totalFixedLoss (small data : ℕ → ℕ) (x n : ℕ) : ℕ :=
  Nat.rec 0 (fun j z => z + fixedChild small data x j) n

theorem fixed_assembled {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) (a x : ℕ)
    (hx : x < xBound) (ha : a ≤ 1867) (hc : ∀ j < a, checkedFixedChild small data x j = true) :
    wheel x = phi x (cutoff a) + totalFixedLoss small data x a := by
  induction a with
  | zero => simpa [totalFixedLoss] using fs.wheel_ok x
  | succ a ih =>
    have hlt : a < 1867 := by omega
    have hprev := ih hlt.le (fun j hj => hc j (by omega))
    have hitem := fixedChild_correct fs data hx (show a<1868 by omega) (hc a (by omega))
    have he := phi_step (fs.next_ok a hlt) x
    change wheel x = phi x (cutoff (a+1)) +
      (totalFixedLoss small data x a + fixedChild small data x a)
    omega

end A257926Finite.Legendre.Machine
