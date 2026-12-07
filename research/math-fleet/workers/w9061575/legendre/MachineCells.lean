import FusedSound
import Check

namespace A257926Finite.Legendre.Machine

/-- A packed cell contains an output and a step limit. Terminal cells are implicit. -/
def child (small data : ℕ → ℕ) (x j : ℕ) : ℕ :=
  (terminal small j (x / cutoff (j+1))).getD (data j % xBound)

def checkedChild (small data : ℕ → ℕ) (x j : ℕ) : Bool :=
  let y := x / cutoff (j+1)
  match terminal small j y with
  | some _ => true
  | none => decide (fusedRun small (data j / xBound) (initial j y) = data j % xBound)

theorem child_correct {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) {x j : ℕ}
    (hx : x < xBound) (hj : j < 1868) (h : checkedChild small data x j = true) :
    child small data x j = phi (x / cutoff (j+1)) (cutoff j) := by
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  cases he : terminal small j (x / cutoff (j+1)) with
  | some v =>
    simpa [child, he] using (terminal_spec fs hj hy he).symm
  | none =>
    have hv : fusedRun small (data j / xBound) (initial j (x / cutoff (j+1))) =
        data j % xBound := by simpa [checkedChild, he] using h
    have hval := Nat.mod_lt (data j) positive_xBound
    have hm : data j % xBound < modulus := by unfold modulus; unfold xBound at hval; omega
    simpa [child, he] using (fused_accepted fs hj hy hm hv).symm

def totalLoss (small data : ℕ → ℕ) (x n : ℕ) : ℕ :=
  Nat.rec 0 (fun j z => z + child small data x j) n

theorem assembled {small : ℕ → ℕ} (fs : Facts small) (data : ℕ → ℕ) (a x : ℕ)
    (hx : x < xBound) (ha : a ≤ 1867) (hc : ∀ j < a, checkedChild small data x j = true) :
    wheel x = phi x (cutoff a) + totalLoss small data x a := by
  induction a with
  | zero => simpa [totalLoss] using fs.wheel_ok x
  | succ a ih =>
    have hlt : a < 1867 := by omega
    have hprev := ih hlt.le (fun j hj => hc j (by omega))
    have hitem := child_correct fs data hx (show a<1868 by omega) (hc a (by omega))
    have he := phi_step (fs.next_ok a hlt) x
    change wheel x = phi x (cutoff (a+1)) +
      (totalLoss small data x a + child small data x a)
    omega

end A257926Finite.Legendre.Machine
