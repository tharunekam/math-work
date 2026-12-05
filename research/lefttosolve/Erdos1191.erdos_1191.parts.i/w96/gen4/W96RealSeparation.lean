import W69UniformCap
import Mathlib.Algebra.Order.Floor.Semiring

/-! Integer Sidon counterexamples are equivalent to real ones with uniformly separated
unordered pair sums. Nonnegative marks and separation one fix the choice of units. -/

namespace W96RealSeparation

/-- Two sums at distance less than one must come from the same unordered index pair. -/
def UnitSums (x : ℕ → ℝ) : Prop :=
  ∀ a b c d : ℕ, |x a + x c - (x b + x d)| < 1 →
    (a = b ∧ c = d) ∨ (a = d ∧ c = b)

noncomputable def rounded (x : ℕ → ℝ) (i : ℕ) : ℕ := ⌊2 * x i⌋₊

private theorem rounded_bounds {x : ℕ → ℝ} (h : ∀ i, 0 ≤ x i) (i : ℕ) :
    (rounded x i : ℝ) ≤ 2*x i ∧ 2*x i < (rounded x i : ℝ) + 1 :=
  ⟨Nat.floor_le (by linarith only [h i]), Nat.lt_floor_add_one _⟩

theorem pairs_of_rounded_eq {x : ℕ → ℝ} (h : ∀ i, 0 ≤ x i) (sep : UnitSums x)
    {a b c d : ℕ} (e : rounded x a + rounded x c = rounded x b + rounded x d) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  have e' : (rounded x a : ℝ) + rounded x c = (rounded x b : ℝ) + rounded x d := by
    exact_mod_cast e
  apply sep a b c d
  apply abs_lt.mpr
  obtain ⟨ha, ha'⟩ := rounded_bounds h a
  obtain ⟨hb, hb'⟩ := rounded_bounds h b
  obtain ⟨hc, hc'⟩ := rounded_bounds h c
  obtain ⟨hd, hd'⟩ := rounded_bounds h d
  constructor <;> linarith

/-- Rounding twice the real marks preserves their order and certifies the canonical
integer Sidon predicate, including collisions with a doubled mark. -/
theorem rounded_sidon {x : ℕ → ℝ} (h : ∀ i, 0 ≤ x i) (inc : StrictMono x) (sep : UnitSums x) :
    StrictMono (rounded x) ∧ IsSidon (Set.range (rounded x)) := by
  constructor
  · intro i j hij
    have weak : rounded x i ≤ rounded x j := Nat.floor_mono (by linarith only [inc hij])
    apply lt_of_le_of_ne weak
    intro eqn
    have same := pairs_of_rounded_eq h sep (congrArg (fun z : ℕ => z + rounded x i) eqn)
    rcases same with ⟨a, _⟩ | ⟨_, a⟩
    · exact hij.ne a
    · exact hij.ne a
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ eqn
    rcases pairs_of_rounded_eq h sep eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg _ h₁,congrArg _ h₂⟩
    · exact Or.inr ⟨congrArg _ h₁,congrArg _ h₂⟩

theorem unitSums_cast {a : ℕ → ℕ} (inc : StrictMono a) (hs : IsSidon (Set.range a)) :
    UnitSums (fun i => (a i : ℝ)) := by
  intro i j u v hl
  obtain ⟨l,r⟩ := abs_lt.mp hl
  have eqn : a i + a u = a j + a v := by
    rcases lt_trichotomy (a i + a u) (a j + a v) with h | h | h
    · have hn : a i + a u + 1 ≤ a j + a v := h
      have H : (a i : ℝ) + a u + 1 ≤ (a j : ℝ) + a v := by exact_mod_cast hn
      linarith
    · exact h
    · have hn : a j + a v + 1 ≤ a i + a u := h
      have H : (a j : ℝ) + a v + 1 ≤ (a i : ℝ) + a u := by exact_mod_cast hn
      linarith
  rcases hs _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨inc.injective h₁,inc.injective h₂⟩
  · exact Or.inr ⟨inc.injective h₁,inc.injective h₂⟩

/-- The real rank cap differs from its rounded integer counterpart by at most a factor two. -/
theorem root_iff_no_separated_real :
    (type_of% @Erdos1191.erdos_1191.parts.i) ↔
      ¬ ∃ x : ℕ → ℝ, (∀ i, 0 ≤ x i) ∧ StrictMono x ∧ UnitSums x ∧
        ∃ D : ℕ, ∀ k : ℕ, x (2^k) ≤ ((D*(k+1)*(2^k)^2 : ℕ) : ℝ) := by
  rw [W69UniformCap.root_iff_no_uniform_cap]
  constructor
  · rintro noInt ⟨x,pos,inc,sep,D,cap⟩
    obtain ⟨mono,sidon⟩ := rounded_sidon pos inc sep
    apply noInt
    refine ⟨rounded x,mono,sidon,2*D,fun k => ?_⟩
    have scaled := (rounded_bounds pos (2^k)).1.trans
      (mul_le_mul_of_nonneg_left (cap k) (by norm_num : (0 : ℝ) ≤ 2))
    have upper : rounded x (2^k) ≤ 2*(D*(k+1)*(2^k)^2) := by exact_mod_cast scaled
    simpa only [Nat.mul_assoc] using upper
  · rintro noReal ⟨a,inc,hs,D,cap⟩
    apply noReal
    refine ⟨fun i => (a i : ℝ),fun i => Nat.cast_nonneg _,?_,unitSums_cast inc hs,D,?_⟩
    · intro i j hij
      change (a i : ℝ) < (a j : ℝ)
      exact_mod_cast inc hij
    · intro k
      change (a (2^k) : ℝ) ≤ ((D*(k+1)*(2^k)^2 : ℕ) : ℝ)
      exact_mod_cast cap k

end W96RealSeparation
