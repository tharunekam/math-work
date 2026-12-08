import PrimePathClassification
import PrimePathEvenEndpoint

/-! Even exponents in the single-path Euler identity and the combined classification. -/

namespace PrimePathEvenClassification

open BranchPathGain BranchPathTail BranchMultiplierInterval
open PrimePathBarrier PrimePathCyclotomic PrimePathClassification
open PrimePathTerminalReconstruction

private theorem endpoint_good {P : Nat → Prop} {p : Nat} {ss : List Step}
    (h : AllVertices P p ss) : P (endpoint p ss) := by
  induction ss generalizing p with
  | nil => exact h
  | cons s ss ih => exact ih h.2

private theorem last_edge {p : Nat} (ss : List Step) (hp : 0 < p)
    (good : AllVertices NoProperDivisor p ss) (ne : ss ≠ []) :
    ∃ m t, 2 ≤ m ∧ NoProperDivisor t ∧ m ∣ total ss ∧ endpoint p ss + 1 = m*t := by
  induction ss generalizing p with
  | nil => exact False.elim (ne rfl)
  | cons s tail ih =>
    cases tail with
    | nil =>
      refine ⟨factor s, p, two_le_factor s, good.1, ?_, ?_⟩
      · simp [total]
      · have pos := Nat.mul_pos (show 0 < factor s by have := two_le_factor s; omega) hp
        change factor s*p - 1 + 1 = factor s*p
        omega
    | cons a as =>
      have positive : 0 < next s p := PrimePathTerminalBalance.endpoint_positive [s] hp
      obtain ⟨m,t,hm,ht,divides,last⟩ := ih positive good.2 (by simp)
      refine ⟨m,t,hm,ht,?_,last⟩
      exact Nat.dvd_trans divides (Nat.dvd_mul_right _ _)

private theorem no_six : ¬ Realized 1 6 := by
  rintro ⟨ss, good, identity⟩
  have prime := endpoint_good good
  have h := ((PrimePathEvenEndpoint.realizes_iff (by decide : 0 < 1)
    (by decide : 2 ≤ 6) (by decide) ss prime).mp identity).1
  change endpoint 3 ss = 65 at h
  change NoProperDivisor (endpoint 3 ss) at prime
  rw [h] at prime
  exact prime 5 (by decide) (by decide) (by decide)

private theorem no_four_at_seven : ¬ Realized 2 4 := by
  rintro ⟨ss,good,identity⟩
  obtain ⟨he,ht⟩ := (PrimePathEvenEndpoint.realizes_iff (by decide : 0 < 2)
    (by decide : 2 ≤ 4) (by decide) ss (endpoint_good good)).mp identity
  change endpoint 7 ss = 257 at he
  change 2 * total ss = 80 at ht
  have scale : total ss = 40 := by omega
  have nonempty : ss ≠ [] := by
    intro h
    rw [h] at he
    contradiction
  obtain ⟨m,t,two,prime,divides,last⟩ := last_edge ss (by decide : 0 < 7) good nonempty
  rw [he] at last
  rw [scale] at divides
  have divisor : m ∣ Nat.gcd 258 40 := Nat.dvd_gcd ⟨t,last⟩ divides
  have at_most := Nat.le_of_dvd (by decide : 0 < Nat.gcd 258 40) divisor
  change m ≤ 2 at at_most
  have equal : m = 2 := by omega
  rw [equal] at last
  have value : t = 129 := by omega
  rw [value] at prime
  exact prime 3 (by decide) (by decide) (by decide)

private theorem below_ratio {n d a b C D : Nat}
    (small : n*b < d*a) (positive : 0 < C) (lower : a*C ≤ D*b) :
    n*C ≠ d*D := by
  intro eqn
  have bad : n*C*b < d*D*b := by
    calc
      _ = n*b*C := by ac_rfl
      _ < d*a*C := Nat.mul_lt_mul_of_pos_right small positive
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d lower
  rw [eqn] at bad
  exact (Nat.lt_irrefl _ bad)

private theorem small_exponent_two {q : Nat} (hr : Realized 1 q) : q < 9 := by
  by_cases hi : 9 ≤ q
  · obtain ⟨ss,good,h⟩ := hr
    let n := eulerNumerator 3 ss
    let d := eulerDenominator 3 ss
    let y := 2^(q-1)
    have pos : 0 < d := euler_den_pos ss (by decide)
    have power : 2^q = 2*y := by
      calc
        _ = 2^((q-1)+1) := congrArg (2^·) (by omega)
        _ = _ := Nat.pow_add_one'
    have low : 256 ≤ y := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 8 ≤ q-1)
    change n*(2^q+1) = d*(3*y) at h
    rw [power] at h
    rcases PrimePathTwo.gap_at_three ss good with small | large
    · change n*171 < d*256 at small
      exact False.elim (below_ratio small (Nat.succ_pos _) (by omega : 256*(2*y+1) ≤ 3*y*171) h)
    · change d*3 ≤ n*2 at large
      have more := Nat.mul_le_mul_right y large
      have eqn : n*2*y+n = d*3*y := by
        simpa only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] using h
      omega
  · omega

private theorem small_exponent_four {q : Nat} (hr : Realized 2 q) : q < 5 := by
  by_cases hi : 5 ≤ q
  · obtain ⟨ss,good,h⟩ := hr
    let y := 4^(q-1)
    have power : 4^q = 4*y := by
      calc
        _ = 4^((q-1)+1) := congrArg (4^·) (by omega)
        _ = _ := Nat.pow_add_one'
    have low : 256 ≤ y := Nat.pow_le_pow_right (n:=4) (by decide) (by omega : 4 ≤ q-1)
    change eulerNumerator 7 ss * (4^q+1) = eulerDenominator 7 ss * (5*y) at h
    rw [power] at h
    exact False.elim (below_ratio (PrimePathFour.below_fifth ss good) (Nat.succ_pos _)
      (by omega : 256*(4*y+1) ≤ 5*y*205) h)
  · omega

private theorem literal (p : Nat) (h : ∀ d : Fin p, 1 < d.val → ¬ d.val ∣ p) :
    NoProperDivisor p := fun d hd less => h ⟨d,less⟩ hd

set_option maxRecDepth 4096 in
theorem even_exhibits : Realized 1 4 ∧ Realized 1 8 := by
  have h3 := literal 3 (by decide)
  have h11 := literal 11 (by decide)
  have h17 := literal 17 (by decide)
  have h43 := literal 43 (by decide)
  have h257 := literal 257 (by decide)
  exact ⟨⟨[⟨0,2⟩], ⟨h3,h17⟩, by decide⟩,
    ⟨[⟨1,0⟩,⟨1,0⟩,⟨0,2⟩], ⟨h3,h11,h43,h257⟩, by decide⟩⟩

/-- The two even exponents are 4 and 8, both at the smallest scale. -/
theorem even_classified {L q : Nat} (hL : 0 < L) (hq : 2 ≤ q) (even : q%2=0) :
    Realized L q ↔ L=1 ∧ (q=4 ∨ q=8) := by
  constructor
  · intro h
    have ne : q ≠ 2 := by
      intro eqn
      subst q
      obtain ⟨ss,good,hh⟩ := h
      exact PrimePathEvenEndpoint.no_two hL ss (endpoint_good good) hh
    have three : 3 ≤ q := by omega
    have low : L ≤ 2 := by
      by_cases big : 3 ≤ L
      · obtain ⟨ss,good,eqn⟩ := h
        exact False.elim ((Nat.ne_of_lt (PrimePathAllExponents.all_exponents ss big three good)) eqn)
      · omega
    by_cases one : L=1
    · subst L
      have bound := small_exponent_two h
      have six : q ≠ 6 := fun eqn => no_six (eqn ▸ h)
      exact ⟨rfl,by omega⟩
    · have two : L=2 := by omega
      subst L
      have bound := small_exponent_four h
      have four : q=4 := by omega
      exact False.elim (no_four_at_seven (four ▸ h))
  · rintro ⟨rfl,rfl|rfl⟩
    · exact even_exhibits.1
    · exact even_exhibits.2

/-- All exponents q ≥ 2, with no parity assumption. -/
theorem all_classified {L q : Nat} (hL : 0 < L) (hq : 2 ≤ q) :
    Realized L q ↔ (L=1 ∧ (q=3 ∨ q=4 ∨ q=5 ∨ q=7 ∨ q=8)) ∨ (L=2 ∧ q=3) := by
  by_cases even : q%2=0
  · rw [even_classified hL hq even]
    omega
  · have odd : q%2=1 := by omega
    rw [classified hL (by omega) odd]
    omega

end PrimePathEvenClassification
