import Mathlib

/-! Exhaustive monic factorizations over a small prime field. Each pair of monic
factors of total degree d uses exactly d residues. -/

namespace Erdos132.ResidualFactors

open Polynomial
open scoped BigOperators

def digit {R : Type*} [Zero R] [One R] (xs : List R) (i : ℕ) : R :=
  if h : i < xs.length then xs[i] else if i = xs.length then 1 else 0

def polynomial {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 1
  | a::s => C a + X * polynomial s

theorem coefficient {R : Type*} [Semiring R] (s : List R) (i : ℕ) :
    (polynomial s).coeff i = digit s i := by
  induction s generalizing i with
  | nil =>
    cases i <;> simp [polynomial,digit]
  | cons a s ih =>
    cases i with
    | zero => simp [polynomial,digit]
    | succ i =>
      rw [polynomial,coeff_add,coeff_X_mul,ih,coeff_C_of_ne_zero (Nat.succ_ne_zero i),zero_add]
      by_cases hi : i < s.length <;> simp [digit,hi]

theorem degree_word {R : Type*} [Semiring R] [Nontrivial R] (xs : List R) :
    (polynomial xs).natDegree = xs.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coefficient]
    simp [digit,show ¬n < xs.length by omega,show n ≠ xs.length by omega]
  · rw [coefficient]
    simp [digit]

theorem monic_word {R : Type*} [Semiring R] [Nontrivial R] (xs : List R) :
    (polynomial xs).Monic := by
  change (polynomial xs).coeff (polynomial xs).natDegree = 1
  rw [degree_word,coefficient]
  simp [digit]

def words (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range p).flatMap (fun a => (words p k).map (a :: ·))

theorem mem_words {p : ℕ} (xs : List ℕ) (bounded : ∀ a ∈ xs, a < p) :
    xs ∈ words p xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a l ih =>
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a,bounded a (by simp),l,ih (fun t ht => bounded t (by simp [ht])),rfl⟩

def coefficients {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) : List ℕ :=
  (List.range q.natDegree).map (fun i => (q.coeff i).val)

@[simp] theorem num_coefficients {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) :
    (coefficients q).length = q.natDegree := by simp [coefficients]

theorem bounded_coefficients {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) :
    coefficients q ∈ words p q.natDegree := by
  rw [← num_coefficients q]
  apply mem_words
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ZMod.val_lt _

theorem read_coeff {p : ℕ} [NeZero p] {q : Polynomial (ZMod p)} (hq : q.Monic)
    (i : ℕ) : (digit (coefficients q) i : ZMod p) = q.coeff i := by
  by_cases hi : i < q.natDegree
  · simp [digit,coefficients,hi]
  · by_cases he : i = q.natDegree
    · subst i
      simp [digit,hq.coeff_natDegree]
    · have hgt : q.natDegree < i := by omega
      simp [digit,hi,he,coeff_eq_zero_of_natDegree_lt hgt]

def mismatch (p : ℕ) [NeZero p] (s : List ℤ) (l r : List ℕ) : Bool :=
  (List.range (s.length+1)).any fun j =>
    decide ((digit s j : ZMod p) ≠
      ∑ z ∈ Finset.antidiagonal j, (digit l z.1 : ZMod p) * (digit r z.2 : ZMod p))

def noFactors (p : ℕ) [NeZero p] (s : List ℤ) : Bool :=
  (List.range (s.length/2)).all fun k =>
    (words p (k+1)).all fun l =>
      (words p (s.length-(k+1))).all fun r => mismatch p s l r

theorem excluded_factors {p : ℕ} [Fact p.Prime] (s : List ℤ) (pos : 0 < s.length)
    (checked : noFactors p s = true) :
    Irreducible ((polynomial s).map (Int.castRingHom (ZMod p))) := by
  let f := (polynomial s).map (Int.castRingHom (ZMod p))
  have fm : f.Monic := (monic_word s).map _
  have fd : f.natDegree = s.length :=
    ((monic_word s).natDegree_map _).trans (degree_word s)
  have f1 : f ≠ 1 := by
    intro e
    rw [e,natDegree_one] at fd
    omega
  apply (fm.irreducible_iff_lt_natDegree_lt f1).mpr
  intro q qm rangeQ divides
  obtain ⟨kpos,kle⟩ := Finset.mem_Ioc.mp rangeQ
  rw [fd] at kle
  obtain ⟨r,eq⟩ := divides
  have rm := qm.of_mul_monic_left (eq ▸ fm)
  have total : q.natDegree + r.natDegree = s.length := by
    rw [← qm.natDegree_mul rm, ←eq, fd]
  have test := List.all_eq_true.mp checked (q.natDegree-1)
    (List.mem_range.mpr (by omega))
  have step : q.natDegree-1+1 = q.natDegree := by omega
  rw [step] at test
  have left := List.all_eq_true.mp test (coefficients q) (bounded_coefficients q)
  have rem : s.length-q.natDegree = r.natDegree := by omega
  rw [rem] at left
  have right := List.all_eq_true.mp left (coefficients r) (bounded_coefficients r)
  obtain ⟨j,_,bad⟩ := List.any_eq_true.mp right
  apply (of_decide_eq_true bad)
  have val := congrArg (fun t : Polynomial (ZMod p) => t.coeff j) eq
  change ((polynomial s).map (Int.castRingHom (ZMod p))).coeff j = (q*r).coeff j at val
  simpa only [coeff_map, Int.coe_castRingHom, coefficient, coeff_mul,
    read_coeff qm, read_coeff rm] using val

#print axioms excluded_factors

end Erdos132.ResidualFactors
