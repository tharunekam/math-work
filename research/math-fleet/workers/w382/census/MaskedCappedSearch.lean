import CappedSearch

namespace FourTermInterval.MaskedCapped
open FourTermInterval.Capped

def permitted (prior i : Nat) : Bool :=
  (List.range (i/3+1)).all fun d =>
    d==0 || !(prior.testBit (i-d) && prior.testBit (i-2*d) && prior.testBit (i-3*d))

theorem permitted_of_free {chosen : Nat → Bool} {n i : Nat} {prior : Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y, prior.testBit y = true → chosen y = true) : permitted prior i = true := by
  unfold permitted
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : prior.testBit (i-d) = true ∧ prior.testBit (i-2*d) = true := by
      simpa only [Bool.and_eq_true] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ hd3)
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose

def search (cap : Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1,i,prior,need+1 =>
    decide (need+1 ≤ cap (left+1)) &&
    (search cap left (i+1) prior (need+1) ||
     (permitted prior i && search cap left (i+1) (prior ||| 2^i) need))

theorem complete {cap : Nat → Nat} {s : Nat → Bool} {n : Nat} (free : Free s n)
    (bounded : ∀ j r, j+r ≤ n → count s j r ≤ cap r)
    (r i : Nat) (prior : Nat) (need : Nat) (within : i+r ≤ n)
    (past : ∀ x, prior.testBit x = true → s x = true) (enough : need ≤ count s i r) :
    search cap r i prior need = true := by
  induction r generalizing i prior need with
  | zero =>
    have noNeed : need=0 := by simpa only [count] using Nat.eq_zero_of_le_zero enough
    simp only [noNeed,search]
  | succ r ih =>
    cases need with
    | zero => rfl
    | succ need =>
      have c : need+1 ≤ cap (r+1) := enough.trans (bounded i (r+1) within)
      simp only [search,c,decide_true,Bool.true_and,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
      cases chosen : s i with
      | false =>
        left
        exact ih (i+1) prior (need+1) (by omega) past (by simpa only [count,chosen,if_false,Nat.zero_add] using enough)
      | true =>
        right
        refine ⟨permitted_of_free free (by omega) chosen past,?_⟩
        apply ih (i+1) (prior ||| 2^i) need (by omega)
        · intro x hx
          rw [Nat.testBit_or,Bool.or_eq_true_iff] at hx
          rcases hx with old | added
          · exact past x old
          · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at added
            have equal : x=i := by omega
            simpa only [equal] using chosen
        · simp only [count,chosen,if_true] at enough
          omega


theorem upper {cs : List Nat} (known : CapsValid cs) {b : Nat}
    (checked : search (bound cs) cs.length 0 0 (b+1)=false) :
    ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length ≤ b := by
  intro s free
  apply Nat.le_of_not_lt
  intro large
  have impossible := complete free (bound_sound known free) cs.length 0 0 (b+1)
    (by omega) (by simp) (by omega)
  rw [checked] at impossible
  contradiction

end FourTermInterval.MaskedCapped
