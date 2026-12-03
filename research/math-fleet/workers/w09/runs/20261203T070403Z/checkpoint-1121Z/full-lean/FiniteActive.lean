import FiniteGridLicense
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid

/-- Local array indices of the reference rectangles that can occur below
the moderate-dimension threshold. -/
def Active (g i : ℕ) : Prop :=
  g≤34 ∨ (g=35 ∧ i<21) ∨ (g=36 ∧ i<18) ∨ (g=37 ∧ i<17)

instance (g i : ℕ) : Decidable (Active g i) := by unfold Active; infer_instance

def moderateStart : ℕ → ℕ
  | 15 => 207 | 16 => 140 | 17 => 109 | 18 => 92 | 19 => 80 | 20 => 72
  | 21 => 66 | 22 => 61 | 23 => 57 | 24 => 54 | 25 => 52 | 26 => 50 | 27 => 48
  | 28 => 46 | 29 => 45 | 30 => 44 | 31 => 43 | 32 => 42 | 33 => 41
  | 34 | 35 | 36 | 37 | 38 | 39 => 40
  | _ => 229

theorem moderate_above {g n : ℕ} (hg : 15≤g) (hg' : g<40) (hn : moderateStart g≤n) :
    40≤n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g) := by
  let b := moderateStart g
  have h : 40≤b ∧ (b+2)*g^(2*g)≤8*b*(g-1)^(2*g) := by
    dsimp [b]
    interval_cases g <;> decide +kernel
  have hs : g^(2*g) ≤ 8*(g-1)^(2*g) := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ (by omega)
    calc
      b*g^(2*g) ≤ (b+2)*g^(2*g) := by gcongr; omega
      _ ≤ _ := h.2
      _ = _ := by ring
  refine ⟨h.1.trans hn,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  change n=b+j at hj
  subst n
  calc
    (b+j+2)*g^(2*g) = (b+2)*g^(2*g)+j*g^(2*g) := by ring
    _ ≤ 8*b*(g-1)^(2*g)+j*(8*(g-1)^(2*g)) := Nat.add_le_add h.2 (Nat.mul_le_mul_left j hs)
    _ = _ := by ring

def activeHigh (g k : ℕ) := min (upperDim k) (moderateStart g-1)

/-- Each 13-bit digit stores the local reference index and inclusive upper
dimension. Positivity distinguishes the final sentinel. The lower endpoint
is the first unassigned dimension. Every inferred value is checked again. -/
def checkPacked (g k hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (hi<lo)
  | fuel+1, lo, code =>
    if hi<lo then true else
    let d := code%8192-1
    let idx := d/256
    let upper := d%256
    decide (code%8192≠0 ∧ Active g idx) && segmentOK g k ⟨idx,lo,upper⟩ &&
      checkPacked g k hi fuel (upper+1) (code/8192)

theorem selected_packed (g k hi fuel lo n code : ℕ)
    (hc : checkPacked g k hi fuel lo code=true) (hlo : lo≤n) (hhi : n≤hi) :
    ∃ i, i<(recordsFor g).size ∧ Active g i ∧ License n k g (recordAt g i) := by
  induction fuel generalizing lo code with
  | zero => have hh : hi<lo := of_decide_eq_true hc; omega
  | succ fuel ih =>
    have hlt : ¬hi<lo := by omega
    simp only [checkPacked,if_neg hlt,Bool.and_eq_true,decide_eq_true_eq] at hc
    let idx := (code%8192-1)/256
    let top := (code%8192-1)%256
    obtain ⟨⟨⟨_,ha⟩,hs⟩,ht⟩ := hc
    by_cases HH : n≤top
    · have H := license_of_segment g k n ⟨idx,lo,top⟩ hs hlo HH
      exact ⟨idx,H.1,ha,H.2⟩
    · exact ih (top+1) (code/8192) ht (by omega)

#print axioms moderate_above
#print axioms selected_packed
end MO121687.FiniteGrid
