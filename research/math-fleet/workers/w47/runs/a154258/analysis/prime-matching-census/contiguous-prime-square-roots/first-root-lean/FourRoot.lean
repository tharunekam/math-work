import FourPratt044
import FourColumn02
import FourColumn03
import FourColumn04
import FourColumn05
import FourColumn06
import FourColumn07
import FourColumn08
import FourColumn09
import FourColumn10
import FourColumn11
import FourColumn12
import FourColumn13
import FourColumn14
import FourColumn15
import FourColumn16
import FourColumn17
import FourColumn18
import FourColumn19
import FourColumn20
import FourColumn21
import FourColumn22
import FourColumn23
import FourColumn24
import FourColumn25
import FourColumn26
import FourColumn27
import FourColumn28
import FourColumn29
import FourColumn30
import FourColumn31
import FourColumn32
import FourColumn33

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.FourShell

theorem prime_root : Nat.Prime 2100001 := fp2100001

theorem four_for_every_input (i j : ℕ) (hi : 1 < i) (hj : 1 < j)
    (par : Nat.fib i % 2 = 1 ∨ Nat.fib j % 2 = 1)
    (cap : 2100001^2 + Nat.fib i + Nat.fib j^2 < (2100001+1)^2) :
    HasFour 2100001 (2100001^2 + Nat.fib i + Nat.fib j^2) i j := by
  have budget : Nat.fib i + Nat.fib j^2 ≤ 4200002 := by
    change 4410004200001 + Nat.fib i + Nat.fib j^2 < 4410008400004 at cap
    omega
  have ib : i < 34 := by
    by_contra! bad
    have monot := Nat.fib_mono bad
    have large : Nat.fib 34 = 5702887 := by decide +kernel
    omega
  have jb : j < 18 := by
    by_contra! bad
    have monot := Nat.pow_le_pow_left (Nat.fib_mono bad) 2
    have large : Nat.fib 18 ^ 2 = 6677056 := by decide +kernel
    omega
  by_cases eq2 : i = 2
  · subst i
    exact column2 j hj jb par cap
  by_cases eq3 : i = 3
  · subst i
    exact column3 j hj jb par cap
  by_cases eq4 : i = 4
  · subst i
    exact column4 j hj jb par cap
  by_cases eq5 : i = 5
  · subst i
    exact column5 j hj jb par cap
  by_cases eq6 : i = 6
  · subst i
    exact column6 j hj jb par cap
  by_cases eq7 : i = 7
  · subst i
    exact column7 j hj jb par cap
  by_cases eq8 : i = 8
  · subst i
    exact column8 j hj jb par cap
  by_cases eq9 : i = 9
  · subst i
    exact column9 j hj jb par cap
  by_cases eq10 : i = 10
  · subst i
    exact column10 j hj jb par cap
  by_cases eq11 : i = 11
  · subst i
    exact column11 j hj jb par cap
  by_cases eq12 : i = 12
  · subst i
    exact column12 j hj jb par cap
  by_cases eq13 : i = 13
  · subst i
    exact column13 j hj jb par cap
  by_cases eq14 : i = 14
  · subst i
    exact column14 j hj jb par cap
  by_cases eq15 : i = 15
  · subst i
    exact column15 j hj jb par cap
  by_cases eq16 : i = 16
  · subst i
    exact column16 j hj jb par cap
  by_cases eq17 : i = 17
  · subst i
    exact column17 j hj jb par cap
  by_cases eq18 : i = 18
  · subst i
    exact column18 j hj jb par cap
  by_cases eq19 : i = 19
  · subst i
    exact column19 j hj jb par cap
  by_cases eq20 : i = 20
  · subst i
    exact column20 j hj jb par cap
  by_cases eq21 : i = 21
  · subst i
    exact column21 j hj jb par cap
  by_cases eq22 : i = 22
  · subst i
    exact column22 j hj jb par cap
  by_cases eq23 : i = 23
  · subst i
    exact column23 j hj jb par cap
  by_cases eq24 : i = 24
  · subst i
    exact column24 j hj jb par cap
  by_cases eq25 : i = 25
  · subst i
    exact column25 j hj jb par cap
  by_cases eq26 : i = 26
  · subst i
    exact column26 j hj jb par cap
  by_cases eq27 : i = 27
  · subst i
    exact column27 j hj jb par cap
  by_cases eq28 : i = 28
  · subst i
    exact column28 j hj jb par cap
  by_cases eq29 : i = 29
  · subst i
    exact column29 j hj jb par cap
  by_cases eq30 : i = 30
  · subst i
    exact column30 j hj jb par cap
  by_cases eq31 : i = 31
  · subst i
    exact column31 j hj jb par cap
  by_cases eq32 : i = 32
  · subst i
    exact column32 j hj jb par cap
  by_cases eq33 : i = 33
  · subst i
    exact column33 j hj jb par cap
  omega

theorem registered_H2_at_2100001 (n i j : ℕ) (_large : 450 < n)
    (_prime : Nat.Prime 2100001) (cap : n < (2100001+1)^2) (hi : 1 < i) (hj : 1 < j)
    (par : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (eqn : 2100001^2 + Nat.fib i + Nat.fib j^2 = n) :
    ∃ r s t : ℕ, r ≠ 2100001^2 ∧ 3 ≤ r ∧ Odd r ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r + Nat.fib s + Nat.fib t^2 = n ∧
      ∀ d : ℕ, 1 < d → d < r → d ∣ r → 2100001 ≤ d := by
  subst n
  have parity : Nat.fib i % 2 = 1 ∨ Nat.fib j % 2 = 1 := by
    rcases par with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact one_of_four (four_for_every_input i j hi hj parity cap)

#print axioms prime_root
#print axioms four_for_every_input
#print axioms registered_H2_at_2100001
end A154258.FourShell
