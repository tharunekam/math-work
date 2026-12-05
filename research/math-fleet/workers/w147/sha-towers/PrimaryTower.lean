module

public import BSDResearch.FiniteTorsionLayers
public import Mathlib.Order.KonigLemma
public import Lean.Elab.Tactic.Omega

public section

namespace BSDResearch

variable {A : Type*} [AddCommGroup A]

/-- Once two successive power kernels coincide, every element killed by a power
is already killed at the lower level. -/
theorem power_kernel_stabilizes (p B : ℕ)
    (h : ∀ x : A, p ^ (B + 1) • x = 0 → p ^ B • x = 0) :
    ∀ n : ℕ, ∀ x : A, p ^ n • x = 0 → p ^ B • x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa only [pow_zero, one_nsmul] using hx
    simp only [hx0, nsmul_zero]
  | succ n ih =>
    intro x hx
    apply h x
    rw [pow_succ, mul_nsmul']
    apply ih (p • x)
    rwa [← mul_nsmul', ← pow_succ]

/-- With finite p-kernel, unbounded p-primary exponent forces one coherent
tower whose first element has order p when p is prime. -/
theorem exists_compatible_power_tower (p : ℕ)
    (hp : {x : A | p • x = 0}.Finite)
    (unbounded : ¬ ∃ B : ℕ, ∀ n : ℕ, ∀ x : A, p ^ n • x = 0 → p ^ B • x = 0) :
    ∃ f : ℕ → A, (∀ i, p ^ (i + 1) • f i = 0 ∧ p ^ i • f i ≠ 0) ∧
      ∀ i, p • f (i + 1) = f i := by
  classical
  let L (i : ℕ) := {x : A // p ^ (i + 1) • x = 0 ∧ p ^ i • x ≠ 0}
  let (i : ℕ) : Finite (L i) :=
    ((finite_killed_pow p hp (i + 1)).subset
      (show {x : A | p ^ (i + 1) • x = 0 ∧ p ^ i • x ≠ 0} ⊆ _ from
        fun _ hx => hx.1)).to_subtype
  have nonemptyLevel (i : ℕ) : Nonempty (L i) := by
    by_contra emp
    apply unbounded
    refine ⟨i, power_kernel_stabilizes p i ?_⟩
    intro x hx
    by_contra hn
    exact emp ⟨⟨x, hx, hn⟩⟩
  let (i : ℕ) : Nonempty (L i) := nonemptyLevel i
  let proj {i j : ℕ} (hij : i ≤ j) (x : L j) : L i :=
    ⟨p ^ (j - i) • x.val, by
      rw [← mul_nsmul', ← pow_add, show i + 1 + (j - i) = j + 1 by omega]
      exact x.property.1, by
      rw [← mul_nsmul', ← pow_add, show i + (j - i) = j by omega]
      exact x.property.2⟩
  have proj_refl : ∀ ⦃i⦄ (a : L i), proj le_rfl a = a := by
    intro i a
    apply Subtype.ext
    simp only [proj, Nat.sub_self, pow_zero, one_nsmul]
  have proj_trans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (a : L k),
      proj hij (proj hjk a) = proj (hij.trans hjk) a := by
    intro i j k hij hjk a
    apply Subtype.ext
    change p ^ (j - i) • (p ^ (k - j) • a.val) = p ^ (k - i) • a.val
    rw [← mul_nsmul', ← pow_add, show j - i + (k - j) = k - i by omega]
  obtain ⟨s, hs⟩ := exists_seq_forall_proj_of_forall_finite (@proj) proj_refl proj_trans
    (fun _ _ => Set.toFinite _)
  refine ⟨fun i => (s i).val, fun i => (s i).property, ?_⟩
  intro i
  have he := congrArg Subtype.val (hs (Nat.le_succ i))
  simpa [proj] using he

/-- A coherent tower of exact power orders also rules out a bounded exponent. -/
theorem unbounded_iff_compatible_power_tower (p : ℕ)
    (hp : {x : A | p • x = 0}.Finite) :
    (¬ ∃ B : ℕ, ∀ n : ℕ, ∀ x : A, p ^ n • x = 0 → p ^ B • x = 0) ↔
      ∃ f : ℕ → A, (∀ i, p ^ (i + 1) • f i = 0 ∧ p ^ i • f i ≠ 0) ∧
        ∀ i, p • f (i + 1) = f i := by
  refine ⟨exists_compatible_power_tower p hp, ?_⟩
  rintro ⟨f, hf, _⟩ ⟨B, hB⟩
  exact (hf B).2 (hB (B + 1) (f B) (hf B).1)

/-- Finiteness of the entire p-primary part is equivalent to absence of a
compatible exact-order tower when the first power kernel is finite. -/
theorem finite_primary_iff_no_compatible_power_tower (p : ℕ)
    (hp : {x : A | p • x = 0}.Finite) :
    Finite {x : A // ∃ n : ℕ, p ^ n • x = 0} ↔
      ¬ ∃ f : ℕ → A, (∀ i, p ^ (i + 1) • f i = 0 ∧ p ^ i • f i ≠ 0) ∧
        ∀ i, p • f (i + 1) = f i := by
  classical
  constructor
  · intro hfinite
    let := hfinite
    rintro ⟨f, hf, _⟩
    have different {i j : ℕ} (hij : i < j) : f i ≠ f j := by
      intro he
      apply (hf j).2
      rw [← he, show j = (j - (i + 1)) + (i + 1) by omega, pow_add, mul_nsmul',
        (hf i).1, nsmul_zero]
    let embed (i : ℕ) : {x : A // ∃ n : ℕ, p ^ n • x = 0} :=
      ⟨f i, i + 1, (hf i).1⟩
    have hinj : Function.Injective embed := by
      intro i j he
      have hval : f i = f j := congrArg Subtype.val he
      exact le_antisymm (le_of_not_gt (fun h => different h hval.symm))
        (le_of_not_gt (fun h => different h hval))
    let : Finite ℕ := Finite.of_injective embed hinj
    exact not_finite ℕ
  · intro htower
    have bounded : ∃ B : ℕ, ∀ n : ℕ, ∀ x : A, p ^ n • x = 0 → p ^ B • x = 0 := by
      by_contra h
      exact htower (exists_compatible_power_tower p hp h)
    obtain ⟨B, hb⟩ := bounded
    let : Finite {x : A // p ^ B • x = 0} := (finite_killed_pow p hp B).to_subtype
    apply Finite.of_injective (fun x : {x : A // ∃ n : ℕ, p ^ n • x = 0} =>
      (⟨x.val, hb x.property.choose x.val x.property.choose_spec⟩ : {x : A // p ^ B • x = 0}))
    intro x y he
    exact Subtype.ext (congrArg (fun z : {a : A // p ^ B • a = 0} => z.val) he)

end BSDResearch

#print axioms BSDResearch.power_kernel_stabilizes
#print axioms BSDResearch.exists_compatible_power_tower
#print axioms BSDResearch.unbounded_iff_compatible_power_tower
#print axioms BSDResearch.finite_primary_iff_no_compatible_power_tower
