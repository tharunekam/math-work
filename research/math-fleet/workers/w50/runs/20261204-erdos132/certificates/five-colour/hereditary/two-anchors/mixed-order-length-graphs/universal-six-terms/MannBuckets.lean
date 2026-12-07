import Mathlib.RingTheory.PowerBasis
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! The residue-class argument in H. B. Mann's theorem on minimal vanishing sums
of roots of unity. The scalar field and the independent vectors are explicit. -/

open scoped BigOperators

namespace Erdos132.Mann

/-- A minimal zero sum, keeping equal terms at distinct indices. -/
def Minimal {I M : Type*} [Fintype I] [AddCommMonoid M] (z : I → M) : Prop :=
  (∑ i, z i) = 0 ∧ ∀ s : Finset I, (∑ i ∈ s, z i) = 0 → s = ∅ ∨ s = Finset.univ

/-- A minimal zero sum drawn from independent scalar lines uses a single line. -/
theorem one_bucket {F M I J : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Fintype I] [Fintype J] (v : J → M) (ind : LinearIndependent F v)
    (r : I → J) (a : I → F) (h : Minimal (fun i => a i • v (r i))) :
    ∀ i j, r i = r j := by
  classical
  let b (j : J) := ∑ i, if r i = j then a i else 0
  have block (j : J) : b j • v j =
      ∑ i, if r i = j then a i • v (r i) else 0 := by
    dsimp [b]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : r i = j <;> simp [e]
  have vanish : ∑ j, b j • v j = 0 := by
    simp_rw [block]
    rw [Finset.sum_comm]
    simpa using h.1
  have zeros : ∀ j, b j = 0 := (Fintype.linearIndependent_iff.mp ind) b vanish
  intro i j
  let s := Finset.univ.filter (fun k => r k = r i)
  have hz : (∑ k ∈ s, a k • v (r k)) = 0 := by
    change (∑ k ∈ Finset.univ.filter (fun k => r k = r i), _) = 0
    rw [Finset.sum_filter, ← block, zeros, zero_smul]
  have hi : i ∈ s := by simp [s]
  have hu : s = Finset.univ := (h.2 s hz).resolve_left (by
    intro he
    rw [he] at hi
    exact Finset.notMem_empty _ hi)
  have hj : j ∈ s := hu ▸ Finset.mem_univ _
  exact (Finset.mem_filter.mp hj).2.symm

theorem minimal_mul {K I : Type*} [Field K] [Fintype I] {z : I → K}
    (h : Minimal z) (t : K) (ht : t ≠ 0) : Minimal (fun i => z i * t) := by
  constructor
  · rw [← Finset.sum_mul, h.1, zero_mul]
  · intro s hs
    rw [← Finset.sum_mul, mul_eq_zero] at hs
    exact h.2 s (hs.resolve_right ht)

/-- Translating exponent residues moves a missing class to the last slot. -/
theorem avoid_last {p a e : ℕ} (hp : 0 < p) (ha : a < p) (hne : e % p ≠ a) :
    (e + (p - 1 - a)) % p < p - 1 := by
  have hr := Nat.mod_lt e hp
  let u := p - 1 - a
  have hu : u < p := by dsimp [u]; omega
  have eq : (e + u) % p = (e % p + u) % p := by
    rw [Nat.add_mod e u, Nat.mod_eq_of_lt hu]
  change (e + u) % p < p - 1
  rw [eq]
  by_cases small : e % p + u < p
  · rw [Nat.mod_eq_of_lt small]
    dsimp [u] at *
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ e % p + u), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Exponents in a minimal relation collapse modulo p whenever the occupied
shifted residues index independent powers over a field containing θ^p. -/
theorem residues_equal {I F K : Type*} [Fintype I] [Field F] [Field K] [Algebra F K]
    {p d : ℕ} (θ : K) (θ0 : θ ≠ 0) (u : F) (base : algebraMap F K u = θ ^ p)
    (a : I → F) (e : I → ℕ) (minimal : Minimal (fun i => algebraMap F K (a i) * θ ^ e i))
    (shift : ℕ) (bound : ∀ i, (e i + shift) % p < d)
    (ind : LinearIndependent F (fun j : Fin d => θ ^ (j : ℕ))) :
    ∀ i j, e i % p = e j % p := by
  let r (i : I) : Fin d := ⟨(e i + shift) % p, bound i⟩
  let c (i : I) := a i * u ^ ((e i + shift) / p)
  have eq (i : I) : c i • θ ^ (r i).val = (algebraMap F K (a i) * θ ^ e i) * θ ^ shift := by
    dsimp [c, r]
    rw [Algebra.smul_def, map_mul, map_pow, base, ← pow_mul, mul_assoc,
      ← pow_add, Nat.div_add_mod, pow_add, mul_assoc]
  have m : Minimal (fun i => c i • θ ^ (r i).val) := by
    simpa only [eq] using minimal_mul minimal (θ ^ shift) (pow_ne_zero _ θ0)
  intro i j
  have he := congrArg Fin.val (one_bucket _ ind r c m i j)
  exact Nat.ModEq.add_right_cancel' shift (by exact he : e i + shift ≡ e j + shift [MOD p])

end Erdos132.Mann

#print axioms Erdos132.Mann.one_bucket
#print axioms Erdos132.Mann.avoid_last
#print axioms Erdos132.Mann.residues_equal
