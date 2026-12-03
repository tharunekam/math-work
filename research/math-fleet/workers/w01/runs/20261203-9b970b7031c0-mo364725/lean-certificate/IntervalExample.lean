import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Basic

namespace OMA.S_mo_364725

/-- A simplicial complex on `Fin m`: nonempty faces, closed under nonempty subsets. -/
def IsComplex {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  (∀ s ∈ X, s.Nonempty) ∧ ∀ s ∈ X, ∀ t : Finset (Fin m), t.Nonempty → t ⊆ s → t ∈ X

/-- Dimension exactly `n`. -/
def HasDim {m : ℕ} (X : Finset (Finset (Fin m))) (n : ℕ) : Prop :=
  (∃ s ∈ X, s.card = n + 1) ∧ ∀ s ∈ X, s.card ≤ n + 1

/-- The orientation sign of the vertex `v` in the face `s`. -/
def sgn {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : ℤ :=
  (-1) ^ (s.filter (· < v)).card

/-- The coefficient of `t` in the boundary of the chain `c`. -/
def bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : ℤ :=
  ∑ v ∈ Finset.univ \ t, sgn (insert v t) v * c (insert v t)

/-- `c` is a `p`-chain of `X`. -/
def IsChain {m : ℕ} (X : Finset (Finset (Fin m))) (p : ℕ) (c : Finset (Fin m) → ℤ) : Prop :=
  ∀ s, c s ≠ 0 → s ∈ X ∧ s.card = p + 1

/-- All reduced integral homology groups `H̃_p`, `p ≥ 0`, vanish. -/
def Acyclic {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  ∀ p : ℕ, ∀ c : Finset (Fin m) → ℤ, IsChain X p c → (∀ t, bd c t = 0) →
    ∃ d : Finset (Fin m) → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s

end OMA.S_mo_364725

namespace W01MO364725

open OMA.S_mo_364725

abbrev Faces (m : ℕ) := Finset (Fin m)

def basis {m : ℕ} (t s : Faces m) : ℤ := if t = s then 1 else 0

theorem bd_linear {m : ℕ} {ι : Type*} [Fintype ι] (coeff : ι → ℤ)
    (columns : ι → Faces m → ℤ) (s : Faces m) :
    bd (fun u => ∑ i, coeff i * columns i u) s =
      ∑ i, coeff i * bd (columns i) s := by
  classical
  simp only [bd, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  ac_rfl

theorem basis_expansion {m : ℕ} (c : Faces m → ℤ) (s : Faces m) :
    (∑ t, c t * basis t s) = c s := by
  classical
  simp [basis, mul_ite]

theorem bd_basis_expansion {m : ℕ} (c : Faces m → ℤ) (s : Faces m) :
    (∑ t, c t * bd (basis t) s) = bd c s := by
  rw [← bd_linear]
  simp_rw [basis_expansion]

/-- A finite integral identity on unit chains certifies exactness at one degree. -/
theorem fill_from_columns {m p : ℕ} {X : Finset (Faces m)}
    (K L : Faces m → Faces m → ℤ)
    (hK : ∀ t ∈ X, t.card = p + 1 → IsChain X (p + 1) (K t))
    (hKL : ∀ t ∈ X, t.card = p + 1 → ∀ s,
      bd (K t) s + ∑ z, bd (basis t) z * L z s = basis t s)
    (c : Faces m → ℤ) (hc : IsChain X p c) (hz : ∀ z, bd c z = 0) :
    ∃ d : Faces m → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s := by
  classical
  refine ⟨fun s => ∑ t, c t * K t s, ?_, ?_⟩
  · intro s hsum
    by_contra h
    apply hsum
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : c t = 0
    · simp [ht]
    · obtain ⟨htX, htp⟩ := hc t ht
      have hs : K t s = 0 := by
        by_contra hne
        exact h (hK t htX htp s hne)
      simp [hs]
  · intro s
    rw [bd_linear]
    have hcancel : (∑ t, c t * ∑ z, bd (basis t) z * L z s) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, bd_basis_expansion, hz, zero_mul]
      simp
    calc
      _ = (∑ t, c t * bd (K t) s) + ∑ t, c t * ∑ z, bd (basis t) z * L z s := by rw [hcancel, add_zero]
      _ = ∑ t, c t * (bd (K t) s + ∑ z, bd (basis t) z * L z s) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ t, c t * basis t s := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : c t = 0
        · simp [ht]
        · obtain ⟨htX, htp⟩ := hc t ht
          rw [hKL t htX htp s]
      _ = c s := basis_expansion c s

/-- Above the top-dimensional faces every supported chain vanishes. -/
theorem acyclic_of_bounded {m n : ℕ} {X : Finset (Faces m)}
    (hdim : ∀ s ∈ X, s.card ≤ n + 1)
    (h : ∀ p ≤ n, ∀ c : Faces m → ℤ, IsChain X p c → (∀ t, bd c t = 0) →
      ∃ d : Faces m → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s) :
    Acyclic X := by
  intro p c hc hz
  by_cases hp : p ≤ n
  · exact h p hp c hc hz
  refine ⟨fun _ => 0, by simp [IsChain], ?_⟩
  intro s
  have hcs : c s = 0 := by
    by_contra hs
    have ⟨hsX, hsp⟩ := hc s hs
    have := hdim s hsX
    omega
  simp [bd, hcs]

/-- Acyclicity follows from a finite family of integral column identities. -/
theorem acyclic_of_certificate {m n : ℕ} {X : Finset (Faces m)}
    (K L : Fin (n + 1) → Faces m → Faces m → ℤ)
    (hdim : ∀ s ∈ X, s.card ≤ n + 1)
    (hsupport : ∀ i t, t ∈ X → t.card = i.val + 1 → ∀ s, K i t s ≠ 0 →
      s ∈ X ∧ s.card = i.val + 1 + 1)
    (hidentity : ∀ i t, t ∈ X → t.card = i.val + 1 → ∀ s,
      bd (K i t) s + ∑ z, bd (basis t) z * L i z s = basis t s) :
    Acyclic X := by
  apply acyclic_of_bounded hdim
  intro p hp
  let i : Fin (n + 1) := ⟨p, by omega⟩
  exact fill_from_columns (K i) (L i) (hsupport i) (hidentity i)

/-- A supported integral cycle and a detecting row modulo q certify non-exactness. -/
theorem not_acyclic_of_divisibility {m p : ℕ} {X : Finset (Faces m)}
    (q : ℤ) (c row : Faces m → ℤ)
    (hc : IsChain X p c) (hz : ∀ s, bd c s = 0)
    (hrow : ∀ t ∈ X, t.card = p + 1 + 1 → q ∣ ∑ s, bd (basis t) s * row s)
    (hdetect : ¬ q ∣ ∑ s, c s * row s) : ¬ Acyclic X := by
  classical
  intro h
  obtain ⟨d, hd, hbd⟩ := h p c hc hz
  apply hdetect
  have hsum : (∑ s, c s * row s) =
      ∑ t, d t * ∑ s, bd (basis t) s * row s := by
    simp_rw [← hbd, ← bd_basis_expansion d, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  rw [hsum]
  apply Finset.dvd_sum
  intro t _
  by_cases ht : d t = 0
  · simp [ht]
  · obtain ⟨htX, htp⟩ := hd t ht
    exact dvd_mul_of_dvd_right (hrow t htX htp) (d t)

end W01MO364725

namespace W01MO364725.IntervalExample

open OMA.S_mo_364725

def interval : Finset (Faces 2) := {{0}, {1}, {0, 1}}

def edgeColumn (t s : Faces 2) : ℤ :=
  if t = {1} ∧ s = {0, 1} then 1 else 0

def baseColumn (t s : Faces 2) : ℤ :=
  if t = ∅ ∧ s = {0} then 1 else 0

def K (i : Fin 2) (t s : Faces 2) : ℤ :=
  if i = 0 then edgeColumn t s else 0

def L (i : Fin 2) (t s : Faces 2) : ℤ :=
  if i = 0 then baseColumn t s else edgeColumn t s

theorem interval_acyclic : Acyclic interval := by
  apply acyclic_of_certificate (n := 1) K L
  · decide +kernel
  · decide +kernel
  · decide +kernel

def disconnected : Finset (Faces 2) := {{0}, {1}}

def cycle (s : Faces 2) : ℤ :=
  if s = {1} then 1 else if s = {0} then -1 else 0

def row (s : Faces 2) : ℤ := if s = {1} then 1 else 0

theorem disconnected_not_acyclic : ¬ Acyclic disconnected := by
  apply not_acyclic_of_divisibility (p := 0) 2 cycle row
  · unfold IsChain
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end W01MO364725.IntervalExample

#print axioms W01MO364725.IntervalExample.interval_acyclic

#print axioms W01MO364725.IntervalExample.disconnected_not_acyclic
