prelude
import ForwardObligationThinning
import Init.Data.List.Perm

namespace Erdos41.NonconstantSumThinning

open Erdos41.ForwardObligationThinning

def cost (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => f a + cost f xs

def Uniform (xs : List Nat) : Prop := ∃ a, xs = List.replicate xs.length a

def Strict (f : Nat → Nat) : Prop := ∀ ⦃i j⦄, i < j → f i < f j

def UniqueNonconstant (f : Nat → Nat) (h : Nat) : Prop :=
  ∀ xs ys : List Nat, xs.length = h → ys.length = h → ¬ Uniform xs → ¬ Uniform ys →
    cost f xs = cost f ys → xs.Perm ys

def UniqueOn (f : Nat → Nat) (h : Nat) (keep : Nat → Prop) : Prop :=
  ∀ xs ys : List Nat, xs.length = h → ys.length = h →
    (∀ a ∈ xs, keep a) → (∀ a ∈ ys, keep a) → cost f xs = cost f ys → xs.Perm ys

private theorem mono {f : Nat → Nat} (hf : Strict f) {a b : Nat} (hab : a ≤ b) :
    f a ≤ f b := by
  by_cases eq : a = b
  · simp [eq]
  · have := hf (show a < b by omega)
    omega

private theorem upper {f : Nat → Nat} (hf : Strict f) (a : Nat) (xs : List Nat)
    (hx : ∀ b ∈ xs, b ≤ a) : cost f xs ≤ xs.length * f a := by
  induction xs with
  | nil => simp [cost]
  | cons b xs ih =>
    have hb := mono hf (hx b (by simp))
    have ht := ih (fun k hk => hx k (by simp [hk]))
    simp only [cost, List.length_cons, Nat.succ_mul]
    omega

private theorem constant_at_upper {f : Nat → Nat} (hf : Strict f) (a : Nat) (xs : List Nat)
    (hx : ∀ b ∈ xs, b ≤ a) (eq : cost f xs = xs.length * f a) :
    xs = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := hx b (by simp)
    have ht : ∀ k ∈ xs, k ≤ a := fun k hk => hx k (by simp [hk])
    have hub := upper hf a xs ht
    simp only [cost, List.length_cons, Nat.succ_mul] at eq
    have e : b = a := by
      by_cases e : b = a
      · exact e
      · have low := hf (show b < a by omega)
        omega
    subst b
    have et := ih ht (by omega)
    simpa only [List.length_cons, List.replicate_succ] using congrArg (List.cons a) et

private theorem replicate_cost (f : Nat → Nat) (a h : Nat) :
    cost f (List.replicate h a) = h * f a := by
  induction h with
  | zero => simp [cost]
  | succ h ih =>
    simp only [List.replicate_succ, cost, ih, Nat.succ_mul]
    omega

private def Record (f : Nat → Nat) (h i j : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = h ∧ ¬ Uniform xs ∧ cost f xs = h * f i ∧ i < j ∧ j ∈ xs

private theorem has_record {f : Nat → Nat} {h i : Nat} (hf : Strict f) (xs : List Nat)
    (len : xs.length = h) (nc : ¬ Uniform xs) (c : cost f xs = h * f i) :
    ∃ j, Record f h i j := by
  classical
  by_cases e : ∃ j ∈ xs, i < j
  · obtain ⟨j, hj, hi⟩ := e
    exact ⟨j, xs, len, nc, c, hi, hj⟩
  · have ub : ∀ j ∈ xs, j ≤ i := by
      intro j hj
      by_cases u : j ≤ i
      · exact u
      · exact False.elim (e ⟨j, hj, by omega⟩)
    exact False.elim (nc ⟨i, constant_at_upper hf i xs ub (by simpa [len] using c)⟩)

noncomputable def targets (f : Nat → Nat) (h i : Nat) : List Nat := by
  classical
  exact if w : ∃ j, Record f h i j then [Classical.choose w] else []

theorem one_target (f : Nat → Nat) (h i : Nat) : (targets f h i).length ≤ 1 := by
  classical
  unfold targets
  split <;> simp

private theorem lower_and_equal {f : Nat → Nat} (hf : Strict f) (xs : List Nat) :
    xs.length * f 0 ≤ cost f xs ∧
    (cost f xs = xs.length * f 0 → xs = List.replicate xs.length 0) := by
  induction xs with
  | nil => simp [cost]
  | cons a t ih =>
    obtain ⟨below, agree⟩ := ih
    have fa := mono hf (show 0 ≤ a by omega)
    simp only [cost, List.length_cons, Nat.succ_mul]
    constructor
    · omega
    · intro eq
      have a0 : a = 0 := by
        by_cases az : a = 0
        · exact az
        · have strict := hf (show 0 < a by omega)
          omega
      subst a
      have tail := agree (by omega)
      simpa only [List.replicate_succ] using congrArg (List.cons 0) tail

theorem first_free {f : Nat → Nat} (hf : Strict f) (h : Nat) : targets f h 0 = [] := by
  classical
  have hnone : ¬ ∃ j, Record f h 0 j := by
    rintro ⟨j, xs, size, nonconstant, price, _, _⟩
    exact nonconstant ⟨0, (lower_and_equal hf xs).2 (by simpa [size] using price)⟩
  simp [targets, hnone]

private theorem no_opposite {f : Nat → Nat} {h i : Nat} (hf : Strict f)
    (hu : UniqueNonconstant f h) (hi : Chosen (targets f h) i) (xs : List Nat)
    (le : xs.length = h) (nc : ¬ Uniform xs) (kept : ∀ k ∈ xs, Chosen (targets f h) k)
    (c : cost f xs = h * f i) : False := by
  classical
  have existsJ := has_record hf xs le nc c
  let j := Classical.choose existsJ
  have hj : Record f h i j := Classical.choose_spec existsJ
  obtain ⟨ys, ly, ny, cy, forward, member⟩ := hj
  have eqv := hu ys xs ly le ny nc (cy.trans c.symm)
  have forbidden := excludes (targets f h) hi forward
    (show j ∈ targets f h i by simp [targets, existsJ, j])
  exact forbidden (kept j (eqv.mem_iff.mp member))

private theorem rep_mem (a : Nat) {h : Nat} (hh : 0 < h) : a ∈ List.replicate h a := by
  cases h with
  | zero => omega
  | succ h => simp [List.replicate_succ]

theorem selected_unique {f : Nat → Nat} {h : Nat} (hf : Strict f) (hh : 0 < h)
    (hu : UniqueNonconstant f h) : UniqueOn f h (Chosen (targets f h)) := by
  classical
  intro xs ys lx ly kx ky eq
  by_cases ux : Uniform xs
  · obtain ⟨a, ex⟩ := ux
    rw [lx] at ex
    have ha := kx a (by rw [ex]; exact rep_mem a hh)
    have cx : cost f xs = h * f a := by rw [ex, replicate_cost]
    by_cases uy : Uniform ys
    · obtain ⟨b, ey⟩ := uy
      rw [ly] at ey
      have cy : cost f ys = h * f b := by rw [ey, replicate_cost]
      have scale : h * f a = h * f b := cx.symm.trans (eq.trans cy)
      have vals : f a = f b := Nat.eq_of_mul_eq_mul_left hh scale
      have ab : a = b := by
        by_cases l : a < b
        · have := hf l
          omega
        · by_cases r : b < a
          · have := hf r
            omega
          · omega
      rw [ex, ey, ab]
    · exact False.elim (no_opposite hf hu ha ys ly uy ky (eq.symm.trans cx))
  · by_cases uy : Uniform ys
    · obtain ⟨a, ey⟩ := uy
      rw [ly] at ey
      have ha := ky a (by rw [ey]; exact rep_mem a hh)
      have cy : cost f ys = h * f a := by rw [ey, replicate_cost]
      exact False.elim (no_opposite hf hu ha xs lx ux kx (eq.trans cy))
    · exact hu xs ys lx ly ux uy eq

theorem half_prefix (f : Nat → Nat) (h n : Nat) : n ≤ 2 * tally (targets f h) n := by
  have b := prefix_bound (targets f h) 1 (one_target f h) n
  omega

theorem strict_half_prefix {f : Nat → Nat} (hf : Strict f) (h n : Nat) :
    n + 2 ≤ 2 * tally (targets f h) (n + 1) := by
  have b := first_free_prefix_bound (targets f h) 1 (one_target f h) (first_free hf h) n
  omega

#print axioms strict_half_prefix
#print axioms selected_unique
#print axioms half_prefix

end Erdos41.NonconstantSumThinning
