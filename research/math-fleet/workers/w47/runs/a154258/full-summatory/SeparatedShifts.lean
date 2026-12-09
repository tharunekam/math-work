import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace A154258.FullMean

private def Gap (a b : ℕ) : Prop := 9*a ≤ 8*b ∨ 9*b ≤ 8*a

private theorem next_le_twice (n : ℕ) (hn : 0<n) : Nat.fib (n+1) ≤ 2*Nat.fib n := by
  cases n with
  | zero => omega
  | succ k =>
    change Nat.fib (k+2) ≤ 2*Nat.fib (k+1)
    rw [Nat.fib_add_two]
    have h := Nat.fib_le_fib_succ (n := k)
    omega

private theorem ordered_linear_gap {i j : ℕ} (hi : 2≤i) (hij : i<j) :
    9*Nat.fib i ≤ 8*Nat.fib j := by
  have prev := next_le_twice (i-1) (by omega)
  rw [show i-1+1=i by omega] at prev
  have step := Nat.fib_add_one (show i≠0 by omega)
  have later := Nat.fib_mono (show i+1≤j by omega)
  omega

private theorem ordered_square_gap {i j : ℕ} (hi : 2≤i) (hij : i<j) :
    9*Nat.fib i^2 ≤ 8*Nat.fib j^2 := by
  have sq := Nat.pow_le_pow_left (ordered_linear_gap hi hij) 2
  nlinarith only [sq, Nat.zero_le (Nat.fib j^2)]

/-- A square is isolated between two consecutive Fibonacci numbers by an explicit factor. -/
theorem square_bracket (n : ℕ) (hn : 0<n) :
    9*Nat.fib (2*n+2) ≤ 8*Nat.fib (n+2)^2 ∧
    5*Nat.fib (n+2)^2 ≤ 4*Nat.fib (2*n+3) := by
  have lo : Nat.fib (2*n+2)+Nat.fib n^2 = Nat.fib (n+2)^2 := by
    rw [Nat.fib_two_mul_add_two n, Nat.fib_add_two (n := n)]
    ring
  have hi : Nat.fib (2*n+3) = Nat.fib (n+2)^2 + Nat.fib (n+1)^2 := by
    rw [show 2*n+3=2*(n+1)+1 by omega,Nat.fib_two_mul_add_one]
  have small : Nat.fib (n+2) ≤ 3*Nat.fib n := by
    rw [Nat.fib_add_two]
    have h := next_le_twice n hn
    omega
  have mid : Nat.fib (n+2) ≤ 2*Nat.fib (n+1) := next_le_twice (n+1) (by omega)
  have sq1 := Nat.pow_le_pow_left small 2
  have sq2 := Nat.pow_le_pow_left mid 2
  constructor <;> nlinarith only [lo,hi,sq1,sq2]

private theorem cross_gap (s t : ℕ) (ht : 3≤t) : Gap (Nat.fib s) (Nat.fib t^2) := by
  let n := t-2
  have eq : n+2=t := by dsimp [n]; omega
  obtain ⟨lower,upper⟩ := square_bracket n (by dsimp [n]; omega)
  rw [eq] at lower upper
  by_cases ind : s≤2*n+2
  · left
    have seen := Nat.fib_mono ind
    omega
  · right
    have seen := Nat.fib_mono (show 2*n+3≤s by omega)
    omega

private theorem disjoint_leaders {A B a b : ℕ}
    (gap : Gap A B) (sa : 8*a<A) (sb : 8*b<B) : A+a ≠ B+b := by
  rcases gap with h | h <;> omega

private theorem recover_leader {f : ℕ → ℕ}
    (spaced : ∀ {i j : ℕ}, 2≤i → i<j → 9*f i ≤ 8*f j)
    {i j a b : ℕ} (hi : 2≤i) (hj : 2≤j) (sa : 8*a<f i) (sb : 8*b<f j)
    (same : f i+a=f j+b) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (disjoint_leaders (Or.inl (spaced hi h)) sa sb same)
  · exact h
  · exact False.elim (disjoint_leaders (Or.inr (spaced hj h)) sa sb same)

private theorem recover_value {f : ℕ → ℕ}
    (spaced : ∀ {i j : ℕ}, 2≤i → i<j → 9*f i ≤ 8*f j)
    {i j : ℕ} (hi : 2≤i) (hj : 2≤j) (pos : 0<f i) (same : f i=f j) : i=j := by
  have p2 : 0<f j := same ▸ pos
  exact recover_leader spaced hi hj (a:=0) (b:=0) (by simpa using pos) (by simpa using p2)
    (by simpa using same)

/-- Any two retained pairs with the same shift have identical ordered indices. -/
theorem separated_shift_injective {s t u v : ℕ}
    (hs : 3≤s) (ht : 3≤t) (hu : 3≤u) (hv : 3≤v)
    (left : 8*Nat.fib t^2 < Nat.fib s ∨ 8*Nat.fib s < Nat.fib t^2)
    (right : 8*Nat.fib v^2 < Nat.fib u ∨ 8*Nat.fib u < Nat.fib v^2)
    (cost : Nat.fib s+Nat.fib t^2=Nat.fib u+Nat.fib v^2) : s=u ∧ t=v := by
  rcases left with ls | lt <;> rcases right with rs | rt
  · have equal : s=u := recover_leader ordered_linear_gap (by omega) (by omega) ls rs cost
    subst u
    have pos : 0<Nat.fib t^2 := pow_pos (Nat.fib_pos.mpr (by omega)) _
    exact ⟨rfl,recover_value (f:=fun k => Nat.fib k^2) ordered_square_gap
      (by omega) (by omega) pos (by omega)⟩
  · exact False.elim (disjoint_leaders (cross_gap s v hv) ls rt (by omega))
  · exact False.elim (disjoint_leaders (cross_gap u t ht) rs lt (by omega))
  · have equal : t=v := recover_leader (f:=fun k => Nat.fib k^2)
      ordered_square_gap (by omega) (by omega) lt rt (by omega)
    subst v
    exact ⟨recover_value ordered_linear_gap (by omega) (by omega)
      (Nat.fib_pos.mpr (by omega)) (by omega),rfl⟩

#print axioms square_bracket
#print axioms separated_shift_injective

end A154258.FullMean
