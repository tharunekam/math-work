import Init

/-! Ordered representations in positional rectangles. Local digit sets may vary
from block to block. Their peak fibers are specified by distinct left summands.
The local pigeonhole and swap inequalities are inputs to the global bound. -/
namespace Erdos28.Rectangle

structure Block (B : Nat) where
  accepts : Nat → Prop
  size : Nat
  peak : Nat
  sum : Nat
  left : Nat → Nat
  right : Nat → Nat
  peak_pos : 0 < peak
  localCount : size * size ≤ (2 * B - 1) * peak
  twoChoices : 1 < size → 2 ≤ peak
  fiber : ∀ i < peak, left i < B ∧ accepts (left i) ∧ accepts (right i) ∧
    right i < B ∧ left i + right i = sum
  distinct : ∀ i j, i < peak → j < peak → left i = left j → i = j

def size {B : Nat} : List (Block B) → Nat
  | [] => 1
  | b :: bs => b.size * size bs

def peak {B : Nat} : List (Block B) → Nat
  | [] => 1
  | b :: bs => b.peak * peak bs

def target {B : Nat} : List (Block B) → Nat
  | [] => 0
  | b :: bs => b.sum + B * target bs

def active {B : Nat} : List (Block B) → Nat
  | [] => 0
  | b :: bs => if 1 < b.size then active bs + 1 else active bs

def accepts {B : Nat} : List (Block B) → Nat → Prop
  | [], x => x = 0
  | b :: bs, x => ∃ d y, d < B ∧ b.accepts d ∧ accepts bs y ∧ x = d + B * y

/-- Gluing peak fibers gives distinct left summands for a common integer target.
Its digits may create carries. Uniqueness is needed only for individual operands. -/
theorem glue {B : Nat} (hB : 0 < B) (bs : List (Block B)) :
    ∃ f g : Nat → Nat,
      (∀ i < peak bs, accepts bs (f i) ∧ accepts bs (g i) ∧ f i + g i = target bs) ∧
      (∀ i j, i < peak bs → j < peak bs → f i = f j → i = j) := by
  induction bs with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro _ _; exact ⟨rfl, rfl, rfl⟩
    · intro i j hi hj _
      change i < 1 at hi
      change j < 1 at hj
      omega
  | cons b bs ih =>
    obtain ⟨f, g, h, inj⟩ := ih
    have divlt (i : Nat) (hi : i < peak (b :: bs)) : i / b.peak < peak bs := by
      apply (Nat.div_lt_iff_lt_mul b.peak_pos).2
      simpa only [peak, Nat.mul_comm] using hi
    let u i := b.left (i % b.peak) + B * f (i / b.peak)
    let v i := b.right (i % b.peak) + B * g (i / b.peak)
    refine ⟨u, v, ?_, ?_⟩
    · intro i hi
      obtain ⟨hl, hal, har, hr, hs⟩ := b.fiber _ (Nat.mod_lt i b.peak_pos)
      obtain ⟨hf, hg, hfg⟩ := h _ (divlt i hi)
      refine ⟨⟨_, _, hl, hal, hf, rfl⟩, ⟨_, _, hr, har, hg, rfl⟩, ?_⟩
      simp only [u, v, target, ← hs, ← hfg, Nat.mul_add]
      omega
    · intro i j hi hj he
      have hl := (b.fiber _ (Nat.mod_lt i b.peak_pos)).1
      have hr := (b.fiber _ (Nat.mod_lt j b.peak_pos)).1
      have low := congrArg (fun x => x % B) he
      simp only [u, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at low
      have hm := b.distinct _ _ (Nat.mod_lt i b.peak_pos) (Nat.mod_lt j b.peak_pos) low
      change b.left _ + _ = b.left _ + _ at he
      rw [low] at he
      have hd := inj _ _ (divlt i hi) (divlt j hj)
        (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
      have h1 := Nat.mod_add_div i b.peak
      rw [hm, hd, Nat.mod_add_div] at h1
      exact h1.symm

def Bounded (A : Nat → Prop) (M : Nat) : Prop :=
  ∀ n s : Nat, ∀ f g : Nat → Nat,
    (∀ i < n, A (f i) ∧ A (g i) ∧ f i + g i = s) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ M

theorem peak_le {B M : Nat} (hB : 0 < B) (bs : List (Block B)) (A : Nat → Prop)
    (sub : ∀ x, accepts bs x → A x) (cap : Bounded A M) : peak bs ≤ M := by
  obtain ⟨f, g, h, inj⟩ := glue hB bs
  apply cap (peak bs) (target bs) f g _ inj
  intro i hi
  obtain ⟨a, b, eq⟩ := h i hi
  exact ⟨sub _ a, sub _ b, eq⟩

theorem productBounds {B : Nat} (bs : List (Block B)) :
    2 ^ active bs ≤ peak bs ∧
    size bs * size bs ≤ (2 * B - 1) ^ active bs * peak bs := by
  induction bs with
  | nil => simp [active, size, peak]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hb : 1 < b.size
    · simp only [active, if_pos hb, size, peak, Nat.pow_succ]
      constructor
      · simpa only [Nat.mul_comm] using Nat.mul_le_mul (b.twoChoices hb) h1
      · calc
          _ = (b.size * b.size) * (size bs * size bs) := by ac_rfl
          _ ≤ ((2 * B - 1) * b.peak) * ((2 * B - 1) ^ active bs * peak bs) :=
            Nat.mul_le_mul b.localCount h2
          _ = _ := by ac_rfl
    · simp only [active, if_neg hb, size, peak]
      have one : 1 ≤ b.peak := b.peak_pos
      have small : b.size * b.size ≤ b.peak := by
        have hs : b.size ≤ 1 := by omega
        have hh := Nat.mul_le_mul hs hs
        omega
      constructor
      · simpa only [Nat.one_mul] using Nat.mul_le_mul one h1
      · calc
          _ = (b.size*b.size) * (size bs * size bs) := by ac_rfl
          _ ≤ b.peak * ((2*B-1)^active bs * peak bs) := Nat.mul_le_mul small h2
          _ = _ := by ac_rfl

theorem rectangleBound {B M : Nat} (hB : 0 < B) (bs : List (Block B)) (A : Nat → Prop)
    (sub : ∀ x, accepts bs x → A x) (cap : Bounded A M) :
    peak bs ≤ M ∧ active bs ≤ M.log2 ∧ size bs ^ 2 ≤ (2 * B - 1) ^ M.log2 * M := by
  have hm := peak_le hB bs A sub cap
  obtain ⟨ht, hs⟩ := productBounds bs
  have power : 2 ^ active bs ≤ M := Nat.le_trans ht hm
  have hp : 0 < 2 ^ active bs := Nat.pow_pos (by decide)
  have a := (Nat.le_log2 (by omega : M ≠ 0)).2 power
  refine ⟨hm, a, ?_⟩
  rw [Nat.pow_two]
  exact Nat.le_trans hs (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) a) hm)

#print axioms glue
#print axioms rectangleBound
end Erdos28.Rectangle
