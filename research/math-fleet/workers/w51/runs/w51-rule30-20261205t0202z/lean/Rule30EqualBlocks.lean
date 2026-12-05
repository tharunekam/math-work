import Rule30SixWindow
import Rule30MaskedDeadline

/-! # Two fixed-length blocks without padding

One complete block takes every eastern six-cell window into a common
stable stage. A periodic selector would then repeat the center and
masked eastern observations at two distinct ages.
-/

namespace W51.MixedClock.EqualBlocks

/-- A fresh/stable six-cell strip certificate for two compulsory words. -/
structure Certificate where
  length : ℕ
  positive : 0 < length
  symbol : Bool → ℕ → Bool
  phase : Bool → Bool → ℕ → Window → Bool
  initial : ∀ m x, phase false m 0 x = true
  tick : ∀ l m j, j < length → ∀ x z, phase l m j x = true →
    phase l m (j+1) (step (symbol m j) z x) = true
  restart : ∀ l m m' x, phase l m length x = true → phase true m' 0 x = true
  stable_masked : ∀ m j, j < length → ∀ x y, phase true m j x = true → phase true m j y = true →
    (symbol m j || x.one) = (symbol m j || y.one)

def follows (C : Certificate) (N : ℕ) (label : ℕ → Bool) : Prop :=
  ∀ b j : ℕ, j < C.length →
    Rule30.centerColumn (N+C.length*b+j) = C.symbol (label b) j

private def stage : ℕ → Bool
  | 0 => false
  | _+1 => true

private theorem stage_of_pos (b : ℕ) (hb : 0<b) : stage b = true := by
  cases b with
  | zero => omega
  | succ b => rfl

private theorem ticks {C : Certificate} {N : ℕ} {label : ℕ → Bool} (hc : follows C N label)
    (b : ℕ) (l : Bool) (enter : C.phase l (label b) 0 (take (N+C.length*b))=true)
    (j : ℕ) (hj : j ≤ C.length) :
    C.phase l (label b) j (take (N+C.length*b+j))=true := by
  induction j with
  | zero => exact enter
  | succ j ih =>
    have small : j < C.length := by omega
    rw [show N+C.length*b+(j+1) = (N+C.length*b+j)+1 by omega, take_succ, hc b j small]
    exact C.tick l (label b) j small _ _ (ih (by omega))

private theorem enters {C : Certificate} {N : ℕ} {label : ℕ → Bool} (hc : follows C N label)
    (b : ℕ) : C.phase (stage b) (label b) 0 (take (N+C.length*b))=true := by
  induction b with
  | zero => exact C.initial _ _
  | succ b ih =>
    have finish := ticks hc b (stage b) ih C.length (Nat.le_refl _)
    simpa only [stage, Nat.mul_succ, Nat.add_assoc] using C.restart (stage b) (label b) (label (b+1)) _ finish

private theorem admitted {C : Certificate} {N : ℕ} {label : ℕ → Bool} (hc : follows C N label)
    (b j : ℕ) (hb : 0<b) (hj : j<C.length) :
    C.phase true (label b) j (take (N+C.length*b+j))=true := by
  have h := ticks hc b (stage b) (enters hc b) j (by omega)
  simpa only [stage_of_pos b hb] using h

private theorem locate (L : ℕ) (positive : 0<L) (k : ℕ) :
    ∃ b j : ℕ, 0<b ∧ j<L ∧ L+k = L*b+j := by
  induction k with
  | zero => exact ⟨1,0,by decide,positive,by simp⟩
  | succ k ih =>
    obtain ⟨b,j,hb,hj,at_j⟩ := ih
    by_cases within : j+1<L
    · exact ⟨b,j+1,hb,within,by omega⟩
    · exact ⟨b+1,0,by omega,positive,by rw [Nat.mul_succ]; omega⟩

/-- The finite strip certificate excludes all periodic selectors after every onset. -/
theorem excludes (C : Certificate) (N p : ℕ) (label : ℕ → Bool) (hp : 0<p)
    (per : ∀ b, label (b+p) = label b) : ¬ follows C N label := by
  intro hc
  let T := N+C.length
  let U := T+C.length*p
  have ages : T<U := by have h := Nat.mul_pos C.positive hp; dsimp [U]; omega
  have paired (k : ℕ) :
      Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) ∧
      (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) =
        (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) := by
    obtain ⟨b,j,hb,hj,h⟩ := locate C.length C.positive k
    have ht : T+k = N+C.length*b+j := by dsimp [T]; omega
    have hu : U+k = N+C.length*(b+p)+j := by dsimp [U,T]; rw [Nat.mul_add]; omega
    have a := hc b j hj
    have b' := hc (b+p) j hj
    have x := admitted hc b j hb hj
    have y := admitted hc (b+p) j (by omega) hj
    rw [per b] at b' y
    rw [ht,hu]
    refine ⟨a.trans b'.symm, ?_⟩
    rw [a,b']
    exact C.stable_masked (label b) j hj _ _ x y
  obtain ⟨k, bad⟩ := masked_distinguishes T U ages (fun k => (paired k).1)
  exact bad (paired k).2

end W51.MixedClock.EqualBlocks
