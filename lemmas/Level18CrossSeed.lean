import Unitary53OddPaths

/-! Collisions between successors of two forced factors of the same unitary component. -/
namespace Level18CrossSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd pair_dvd)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)

include unique in
private theorem root_dvd : 53 ∣ n :=
  (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2

include h unique ordinary

private theorem simple {p : ℕ} (mem : p ∈ good) (pn : p ∣ n) : n.factorization p = 1 := by
  obtain ⟨prime, p2, p53⟩ := ordinary p mem
  have pos := (prime.dvd_iff_one_le_factorization h.2.ne').mp pn
  have small : ¬ 2 ≤ n.factorization p := fun le => p53 <|
    (unique p).mp ⟨prime, p2, (prime.pow_dvd_iff_le_factorization h.2.ne').mpr le⟩
  omega

private theorem follow {p finish : ℕ} (xs : List ℕ) (start : p ∈ good) (pn : p ∣ n)
    (valid : UnitaryOrdinaryPaths.follows good p finish xs = true) : finish ∈ good ∧ finish ∣ n := by
  induction xs generalizing p with
  | nil =>
    simp only [UnitaryOrdinaryPaths.follows, decide_eq_true_eq] at valid
    subst finish
    exact ⟨start, pn⟩
  | cons s xs ih =>
    simp only [UnitaryOrdinaryPaths.follows, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨mem, step⟩, rest⟩ := valid
    have form := single_dvd h (mem_pf h.2.ne' (ordinary p start).1 pn)
    rw [simple h unique ordinary start pn, pow_one, Nat.add_comm 1] at form
    obtain ⟨sp, s2, _⟩ := ordinary s mem
    exact ih (p := s) mem (odd_dvd ((Nat.coprime_primes sp Nat.prime_two).mpr s2)
      (step.trans form)) rest

private theorem seeded {m q : ℕ} (qm : q ∈ good) (level : n.factorization 53 % (2*m) = m)
    (modular : q ∣ 53^m+1) : q ∣ n := by
  obtain ⟨qp, q2, _⟩ := ordinary q qm
  exact UnitaryOrdinaryPaths.seed h (by norm_num : Nat.Prime 53) (root_dvd unique) qp q2 level modular

omit h in
private theorem forbidden {r : ℕ} (rm : r ∈ good) (divisor : r^2 ∣ 2*n) : False := by
  obtain ⟨rp, r2, r53⟩ := ordinary r rm
  exact r53 ((unique r).mp ⟨rp, r2,
    odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) divisor⟩)

/-- Distinct ordinary endpoints reached from any two seeds cannot supply the same ordinary prime. -/
theorem meeting_paths {m q z p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (zm : z ∈ good)
    (rm : r ∈ good) (left : UnitaryOrdinaryPaths.follows good q p xs = true)
    (right : UnitaryOrdinaryPaths.follows good z s ys = true) (distinct : p ≠ s)
    (dp : r ∣ p+1) (ds : r ∣ s+1) (qmod : q ∣ 53^m+1) (zmod : z ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  obtain ⟨mp, pn⟩ := follow h unique ordinary xs qm (seeded h unique ordinary qm level qmod) left
  obtain ⟨ms, sn⟩ := follow h unique ordinary ys zm (seeded h unique ordinary zm level zmod) right
  have form := pair_dvd h (mem_pf h.2.ne' (ordinary p mp).1 pn)
    (mem_pf h.2.ne' (ordinary s ms).1 sn) distinct
  rw [simple h unique ordinary mp pn, simple h unique ordinary ms sn, pow_one, pow_one] at form
  have square : r^2 ∣ (1+p)*(1+s) := by simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp ds
  exact forbidden unique ordinary rm (square.trans form)

end Level18CrossSeed

namespace Level18CrossSeed

section Certificates

private theorem p1031 : Nat.Prime 1031 :=
  Repeated53Levels.prime_of_lucas 1031 14 3 [(2, 1), (5, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem p1033 : Nat.Prime 1033 :=
  Repeated53Levels.prime_of_lucas 1033 5 3 [(2, 3), (3, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem p1051 : Nat.Prime 1051 :=
  Repeated53Levels.prime_of_lucas 1051 7 3 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem p1117 : Nat.Prime 1117 :=
  Repeated53Levels.prime_of_lucas 1117 2 3 [(2, 2), (3, 2), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem p1129 : Nat.Prime 1129 :=
  Repeated53Levels.prime_of_lucas 1129 11 3 [(2, 3), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem p1217 : Nat.Prime 1217 :=
  Repeated53Levels.prime_of_lucas 1217 3 3 [(2, 6), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem p1223 : Nat.Prime 1223 :=
  Repeated53Levels.prime_of_lucas 1223 5 3 [(2, 1), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 :=
  Repeated53Levels.prime_of_lucas 1597 11 3 [(2, 2), (3, 1), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem p1613 : Nat.Prime 1613 :=
  Repeated53Levels.prime_of_lucas 1613 3 3 [(2, 2), (13, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem p1873 : Nat.Prime 1873 :=
  Repeated53Levels.prime_of_lucas 1873 10 3 [(2, 4), (3, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem p2141 : Nat.Prime 2141 :=
  Repeated53Levels.prime_of_lucas 2141 2 3 [(2, 2), (5, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem p2447 : Nat.Prime 2447 :=
  Repeated53Levels.prime_of_lucas 2447 5 3 [(2, 1), (1223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1223)
    (by decide +kernel) (by decide +kernel)

private theorem p2531 : Nat.Prime 2531 :=
  Repeated53Levels.prime_of_lucas 2531 2 3 [(2, 1), (5, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem p3001 : Nat.Prime 3001 :=
  Repeated53Levels.prime_of_lucas 3001 14 3 [(2, 3), (3, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem p3821 : Nat.Prime 3821 :=
  Repeated53Levels.prime_of_lucas 3821 3 3 [(2, 2), (5, 1), (191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 191))
    (by decide +kernel) (by decide +kernel)

private theorem p5651 : Nat.Prime 5651 :=
  Repeated53Levels.prime_of_lucas 5651 2 4 [(2, 1), (5, 2), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem p12743 : Nat.Prime 12743 :=
  Repeated53Levels.prime_of_lucas 12743 5 4 [(2, 1), (23, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem p96337 : Nat.Prime 96337 :=
  Repeated53Levels.prime_of_lucas 96337 5 5 [(2, 4), (3, 3), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem p167621 : Nat.Prime 167621 :=
  Repeated53Levels.prime_of_lucas 167621 3 5 [(2, 2), (5, 1), (17, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem p18438311 : Nat.Prime 18438311 :=
  Repeated53Levels.prime_of_lucas 18438311 22 7 [(2, 1), (5, 1), (11, 1), (167621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact p167621)
    (by decide +kernel) (by decide +kernel)

private theorem p103284737 : Nat.Prime 103284737 :=
  Repeated53Levels.prime_of_lucas 103284737 3 7 [(2, 19), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem p315847999 : Nat.Prime 315847999 :=
  Repeated53Levels.prime_of_lucas 315847999 3 8 [(2, 1), (3, 6), (17, 1), (12743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact p12743)
    (by decide +kernel) (by decide +kernel)

private theorem p368766221 : Nat.Prime 368766221 :=
  Repeated53Levels.prime_of_lucas 368766221 2 8 [(2, 2), (5, 1), (18438311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact p18438311)
    (by decide +kernel) (by decide +kernel)

private theorem p433586177 : Nat.Prime 433586177 :=
  Repeated53Levels.prime_of_lucas 433586177 3 8 [(2, 19), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private theorem p638058497 : Nat.Prime 638058497 :=
  Repeated53Levels.prime_of_lucas 638058497 3 8 [(2, 19), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1217)
    (by decide +kernel) (by decide +kernel)

private theorem p734527489 : Nat.Prime 734527489 :=
  Repeated53Levels.prime_of_lucas 734527489 7 8 [(2, 19), (3, 1), (467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 467))
    (by decide +kernel) (by decide +kernel)

private theorem p1122500609 : Nat.Prime 1122500609 :=
  Repeated53Levels.prime_of_lucas 1122500609 3 8 [(2, 19), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p2141)
    (by decide +kernel) (by decide +kernel)

private theorem p1163558287 : Nat.Prime 1163558287 :=
  Repeated53Levels.prime_of_lucas 1163558287 3 8 [(2, 1), (3, 2), (11, 1), (61, 1), (96337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 61)
      · exact p96337)
    (by decide +kernel) (by decide +kernel)

private theorem p1963982849 : Nat.Prime 1963982849 :=
  Repeated53Levels.prime_of_lucas 1963982849 3 8 [(2, 20), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1873)
    (by decide +kernel) (by decide +kernel)

private theorem p2003304449 : Nat.Prime 2003304449 :=
  Repeated53Levels.prime_of_lucas 2003304449 3 8 [(2, 19), (3821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p3821)
    (by decide +kernel) (by decide +kernel)

private theorem p3035103233 : Nat.Prime 3035103233 :=
  Repeated53Levels.prime_of_lucas 3035103233 3 8 [(2, 19), (7, 1), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private theorem p3306160129 : Nat.Prime 3306160129 :=
  Repeated53Levels.prime_of_lucas 3306160129 7 8 [(2, 20), (3, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1051)
    (by decide +kernel) (by decide +kernel)

private theorem p4909957121 : Nat.Prime 4909957121 :=
  Repeated53Levels.prime_of_lucas 4909957121 3 9 [(2, 19), (5, 1), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact p1873)
    (by decide +kernel) (by decide +kernel)

private theorem p5391777793 : Nat.Prime 5391777793 :=
  Repeated53Levels.prime_of_lucas 5391777793 5 9 [(2, 21), (3, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

private theorem p12522618881 : Nat.Prime 12522618881 :=
  Repeated53Levels.prime_of_lucas 12522618881 3 9 [(2, 19), (5, 1), (17, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem p14023131137 : Nat.Prime 14023131137 :=
  Repeated53Levels.prime_of_lucas 14023131137 3 9 [(2, 19), (7, 1), (3821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact p3821)
    (by decide +kernel) (by decide +kernel)

private theorem p22833266689 : Nat.Prime 22833266689 :=
  Repeated53Levels.prime_of_lucas 22833266689 17 9 [(2, 19), (3, 3), (1613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1613)
    (by decide +kernel) (by decide +kernel)

private theorem p22915055617 : Nat.Prime 22915055617 :=
  Repeated53Levels.prime_of_lucas 22915055617 10 9 [(2, 19), (3, 1), (17, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

private theorem p29305077761 : Nat.Prime 29305077761 :=
  Repeated53Levels.prime_of_lucas 29305077761 12 9 [(2, 19), (5, 1), (7, 1), (1597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact p1597)
    (by decide +kernel) (by decide +kernel)

private theorem p38994444289 : Nat.Prime 38994444289 :=
  Repeated53Levels.prime_of_lucas 38994444289 13 9 [(2, 22), (3, 2), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1033)
    (by decide +kernel) (by decide +kernel)

private theorem p49768562689 : Nat.Prime 49768562689 :=
  Repeated53Levels.prime_of_lucas 49768562689 11 9 [(2, 20), (3, 1), (13, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact p1217)
    (by decide +kernel) (by decide +kernel)

private theorem p55824089089 : Nat.Prime 55824089089 :=
  Repeated53Levels.prime_of_lucas 55824089089 7 9 [(2, 21), (3, 1), (19, 1), (467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 467))
    (by decide +kernel) (by decide +kernel)

private theorem p67651502081 : Nat.Prime 67651502081 :=
  Repeated53Levels.prime_of_lucas 67651502081 3 9 [(2, 19), (5, 1), (131, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 131)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem p73908431767 : Nat.Prime 73908431767 :=
  Repeated53Levels.prime_of_lucas 73908431767 3 10 [(2, 1), (3, 2), (13, 1), (315847999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact p315847999)
    (by decide +kernel) (by decide +kernel)

private theorem p79157526529 : Nat.Prime 79157526529 :=
  Repeated53Levels.prime_of_lucas 79157526529 31 10 [(2, 19), (3, 1), (59, 1), (853, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 853))
    (by decide +kernel) (by decide +kernel)

private theorem p87737499649 : Nat.Prime 87737499649 :=
  Repeated53Levels.prime_of_lucas 87737499649 19 10 [(2, 20), (3, 4), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact p1033)
    (by decide +kernel) (by decide +kernel)

private theorem p401154244609 : Nat.Prime 401154244609 :=
  Repeated53Levels.prime_of_lucas 401154244609 7 10 [(2, 19), (3, 1), (13, 1), (23, 1), (853, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 853))
    (by decide +kernel) (by decide +kernel)

private theorem p429603684353 : Nat.Prime 429603684353 :=
  Repeated53Levels.prime_of_lucas 429603684353 3 10 [(2, 21), (127, 1), (1613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 127)
      · exact p1613)
    (by decide +kernel) (by decide +kernel)

private theorem p590149582849 : Nat.Prime 590149582849 :=
  Repeated53Levels.prime_of_lucas 590149582849 11 10 [(2, 19), (3, 2), (7, 1), (17, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact p1051)
    (by decide +kernel) (by decide +kernel)

private theorem p632585453569 : Nat.Prime 632585453569 :=
  Repeated53Levels.prime_of_lucas 632585453569 7 10 [(2, 19), (3, 1), (523, 1), (769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 523)
      · exact (by norm_num : Nat.Prime 769))
    (by decide +kernel) (by decide +kernel)

private theorem p854051782657 : Nat.Prime 854051782657 :=
  Repeated53Levels.prime_of_lucas 854051782657 5 10 [(2, 18), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem p863243862017 : Nat.Prime 863243862017 :=
  Repeated53Levels.prime_of_lucas 863243862017 3 10 [(2, 19), (1031, 1), (1597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact p1031
      · exact p1597)
    (by decide +kernel) (by decide +kernel)

private theorem p1054211571713 : Nat.Prime 1054211571713 :=
  Repeated53Levels.prime_of_lucas 1054211571713 3 10 [(2, 19), (13, 1), (137, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 137)
      · exact p1129)
    (by decide +kernel) (by decide +kernel)

private theorem p1057937686529 : Nat.Prime 1057937686529 :=
  Repeated53Levels.prime_of_lucas 1057937686529 3 10 [(2, 25), (41, 1), (769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 769))
    (by decide +kernel) (by decide +kernel)

private theorem p1101173096449 : Nat.Prime 1101173096449 :=
  Repeated53Levels.prime_of_lucas 1101173096449 11 11 [(2, 19), (3, 2), (109, 1), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109)
      · exact p2141)
    (by decide +kernel) (by decide +kernel)

private theorem p1149633036289 : Nat.Prime 1149633036289 :=
  Repeated53Levels.prime_of_lucas 1149633036289 7 11 [(2, 19), (3, 4), (11, 1), (23, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem p1214030282753 : Nat.Prime 1214030282753 :=
  Repeated53Levels.prime_of_lucas 1214030282753 3 11 [(2, 19), (7, 1), (293, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 293)
      · exact p1129)
    (by decide +kernel) (by decide +kernel)

private theorem p1645619445761 : Nat.Prime 1645619445761 :=
  Repeated53Levels.prime_of_lucas 1645619445761 3 11 [(2, 20), (5, 1), (281, 1), (1117, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 281)
      · exact p1117)
    (by decide +kernel) (by decide +kernel)

private theorem p1708103565313 : Nat.Prime 1708103565313 :=
  Repeated53Levels.prime_of_lucas 1708103565313 5 11 [(2, 19), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem p6512411462861 : Nat.Prime 6512411462861 :=
  Repeated53Levels.prime_of_lucas 6512411462861 2 11 [(2, 2), (5, 1), (883, 1), (368766221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 883)
      · exact p368766221)
    (by decide +kernel) (by decide +kernel)

private theorem p7464222720001 : Nat.Prime 7464222720001 :=
  Repeated53Levels.prime_of_lucas 7464222720001 7 11 [(2, 19), (3, 2), (5, 4), (2531, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact p2531)
    (by decide +kernel) (by decide +kernel)

private theorem p65124114628609 : Nat.Prime 65124114628609 :=
  Repeated53Levels.prime_of_lucas 65124114628609 38 12 [(2, 19), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact p3001)
    (by decide +kernel) (by decide +kernel)

private theorem p72984420155393 : Nat.Prime 72984420155393 :=
  Repeated53Levels.prime_of_lucas 72984420155393 3 12 [(2, 20), (109, 1), (113, 1), (5651, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 113)
      · exact p5651)
    (by decide +kernel) (by decide +kernel)

private theorem p130248229257217 : Nat.Prime 130248229257217 :=
  Repeated53Levels.prime_of_lucas 130248229257217 10 12 [(2, 20), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact p3001)
    (by decide +kernel) (by decide +kernel)

private theorem p157129325936641 : Nat.Prime 157129325936641 :=
  Repeated53Levels.prime_of_lucas 157129325936641 26 12 [(2, 19), (3, 5), (5, 1), (31, 1), (73, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem p1033412632117249 : Nat.Prime 1033412632117249 :=
  Repeated53Levels.prime_of_lucas 1033412632117249 7 13 [(2, 19), (3, 1), (37, 1), (191, 1), (239, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 239)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

private def vertices : List ℕ :=
  [3, 5, 7, 13, 17, 19, 1597, 2447, 103284737, 433586177, 638058497, 734527489, 1122500609, 1163558287, 1963982849, 2003304449, 3035103233, 3306160129, 4909957121, 5391777793, 12522618881, 14023131137, 22833266689, 22915055617, 29305077761, 38994444289, 49768562689, 55824089089, 67651502081, 73908431767, 79157526529, 87737499649, 401154244609, 429603684353, 590149582849, 632585453569, 854051782657, 863243862017, 1054211571713, 1057937686529, 1101173096449, 1149633036289, 1214030282753, 1645619445761, 1708103565313, 6512411462861, 7464222720001, 65124114628609, 72984420155393, 130248229257217, 157129325936641, 1033412632117249]

private theorem vertices_prime : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨p1597, by decide, by decide⟩
  · exact ⟨p2447, by decide, by decide⟩
  · exact ⟨p103284737, by decide, by decide⟩
  · exact ⟨p433586177, by decide, by decide⟩
  · exact ⟨p638058497, by decide, by decide⟩
  · exact ⟨p734527489, by decide, by decide⟩
  · exact ⟨p1122500609, by decide, by decide⟩
  · exact ⟨p1163558287, by decide, by decide⟩
  · exact ⟨p1963982849, by decide, by decide⟩
  · exact ⟨p2003304449, by decide, by decide⟩
  · exact ⟨p3035103233, by decide, by decide⟩
  · exact ⟨p3306160129, by decide, by decide⟩
  · exact ⟨p4909957121, by decide, by decide⟩
  · exact ⟨p5391777793, by decide, by decide⟩
  · exact ⟨p12522618881, by decide, by decide⟩
  · exact ⟨p14023131137, by decide, by decide⟩
  · exact ⟨p22833266689, by decide, by decide⟩
  · exact ⟨p22915055617, by decide, by decide⟩
  · exact ⟨p29305077761, by decide, by decide⟩
  · exact ⟨p38994444289, by decide, by decide⟩
  · exact ⟨p49768562689, by decide, by decide⟩
  · exact ⟨p55824089089, by decide, by decide⟩
  · exact ⟨p67651502081, by decide, by decide⟩
  · exact ⟨p73908431767, by decide, by decide⟩
  · exact ⟨p79157526529, by decide, by decide⟩
  · exact ⟨p87737499649, by decide, by decide⟩
  · exact ⟨p401154244609, by decide, by decide⟩
  · exact ⟨p429603684353, by decide, by decide⟩
  · exact ⟨p590149582849, by decide, by decide⟩
  · exact ⟨p632585453569, by decide, by decide⟩
  · exact ⟨p854051782657, by decide, by decide⟩
  · exact ⟨p863243862017, by decide, by decide⟩
  · exact ⟨p1054211571713, by decide, by decide⟩
  · exact ⟨p1057937686529, by decide, by decide⟩
  · exact ⟨p1101173096449, by decide, by decide⟩
  · exact ⟨p1149633036289, by decide, by decide⟩
  · exact ⟨p1214030282753, by decide, by decide⟩
  · exact ⟨p1645619445761, by decide, by decide⟩
  · exact ⟨p1708103565313, by decide, by decide⟩
  · exact ⟨p6512411462861, by decide, by decide⟩
  · exact ⟨p7464222720001, by decide, by decide⟩
  · exact ⟨p65124114628609, by decide, by decide⟩
  · exact ⟨p72984420155393, by decide, by decide⟩
  · exact ⟨p130248229257217, by decide, by decide⟩
  · exact ⟨p157129325936641, by decide, by decide⟩
  · exact ⟨p1033412632117249, by decide, by decide⟩

end Certificates

/-- Divisors excluded from the odd part at dyadic level eighteen. -/
def forbiddenDivisors : List ℕ :=
  [9, 19, 37, 73, 107, 109, 113, 197, 281, 467, 827, 853, 1033, 1129, 1597, 1613, 1873, 2141, 2307, 2571, 3153, 3651, 3821]

theorem exclusions {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ forbiddenDivisors, n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d := by
  intro d hd
  simp only [forbiddenDivisors, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path hu uniq vertices_prime (q := 7464222720001) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 9) 7464222720001 6
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.square_path hu uniq vertices_prime (q := 1708103565313) (p := 2447) (r := 3)
      [854051782657, 1163558287, 2447] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 19) 1708103565313 6
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.square_path hu uniq vertices_prime (q := 1033412632117249) (p := 1033412632117249) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 37) 1033412632117249 6
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths hu uniq vertices_prime (q := 130248229257217) (p := 6512411462861) (s := 5) (r := 3)
      [65124114628609, 6512411462861] [65124114628609, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 73) 130248229257217 7
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths hu uniq vertices_prime (q := 1149633036289) (p := 19) (s := 1149633036289) (r := 5)
      [19] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 107) 1149633036289 7
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.square_path hu uniq vertices_prime (q := 157129325936641) (p := 17) (r := 3)
      [73908431767, 1597, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 109) 157129325936641 7
      (by decide) (by decide) (by decide +kernel)
  · apply Unitary53OddPaths.square_path hu uniq vertices_prime (q := 72984420155393) (p := 72984420155393) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 113) 72984420155393 7
      (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 103284737) (z := 67651502081)
      (p := 103284737) (s := 67651502081) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 197) 103284737 7
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 197) 67651502081 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 12522618881) (z := 1645619445761)
      (p := 12522618881) (s := 1645619445761) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 281) 12522618881 7
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 281) 1645619445761 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 734527489) (z := 55824089089)
      (p := 734527489) (s := 55824089089) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 467) 734527489 7
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 467) 55824089089 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 433586177) (z := 3035103233)
      (p := 433586177) (s := 3035103233) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 827) 433586177 7
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 827) 3035103233 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 79157526529) (z := 401154244609)
      (p := 79157526529) (s := 401154244609) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 853) 79157526529 7
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 853) 401154244609 7
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 38994444289) (z := 87737499649)
      (p := 38994444289) (s := 87737499649) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1033) 38994444289 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1033) 87737499649 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1054211571713) (z := 1214030282753)
      (p := 1054211571713) (s := 1214030282753) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1129) 1054211571713 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1129) 1214030282753 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 29305077761) (z := 863243862017)
      (p := 29305077761) (s := 863243862017) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1597) 29305077761 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1597) 863243862017 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 22833266689) (z := 429603684353)
      (p := 22833266689) (s := 429603684353) (r := 13) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1613) 22833266689 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1613) 429603684353 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1963982849) (z := 4909957121)
      (p := 1963982849) (s := 4909957121) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1873) 1963982849 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 1873) 4909957121 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 1122500609) (z := 1101173096449)
      (p := 1122500609) (s := 1101173096449) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2141) 1122500609 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2141) 1101173096449 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 632585453569) (z := 1057937686529)
      (p := 632585453569) (s := 1057937686529) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2307) 632585453569 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2307) 1057937686529 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 5391777793) (z := 22915055617)
      (p := 5391777793) (s := 22915055617) (r := 13) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2571) 5391777793 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 2571) 22915055617 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 3306160129) (z := 590149582849)
      (p := 3306160129) (s := 590149582849) (r := 5) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3153) 3306160129 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3153) 590149582849 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 638058497) (z := 49768562689)
      (p := 638058497) (s := 49768562689) (r := 7) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3651) 638058497 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3651) 49768562689 8
        (by decide) (by decide) (by decide +kernel)
  · apply meeting_paths hu uniq vertices_prime (q := 2003304449) (z := 14023131137)
      (p := 2003304449) (s := 14023131137) (r := 3) [] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3821) 2003304449 8
        (by decide) (by decide) (by decide +kernel)
    · exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 3821) 14023131137 8
        (by decide) (by decide) (by decide +kernel)

end Level18CrossSeed
