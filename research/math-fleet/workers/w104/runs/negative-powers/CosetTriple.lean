prelude
import Init.Data.List.Nat.Sum
import Init.Data.List.Sublist
import Init.Data.List.Perm
import Init.Omega
import Init.RCases

namespace A401119.CosetTriple

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

private theorem total_add {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem total_zero {α : Type} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih, Nat.add_zero]

private theorem transpose {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total (f x) ys + total (fun z => total (f z) ys) xs =
      total (fun y => f x y + total (fun z => f z y) xs) ys
    rw [total_add, ih]

private theorem uniform_total {α : Type} (f : α → Nat) (xs : List α) (k : Nat)
    (h : ∀ x ∈ xs, f x = k) : total f xs = xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, h x (by simp), ih (fun z hz => h z (by simp [hz])), List.length_cons, Nat.add_mul]
    simp [Nat.add_comm]

private theorem total_append {α : Type} (f : α → Nat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

private theorem total_map {α β : Type} (g : α → β) (f : β → Nat) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

/-- Both orders of each pair of distinct list positions. A root list without
    duplicates enumerates every ordered pair of distinct roots exactly once. -/
def directions {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map (fun y => (x,y)) ++ xs.map (fun y => (y,x))) ++ directions xs

def bit (b : Bool) : Nat := if b then 1 else 0

def fixed {α : Type} (f : α → Bool) (xs : List α) : Nat := total (fun x => bit (f x)) xs

def joint {α : Type} (f : α → Bool) (p : α × α) : Nat := bit (f p.1 && f p.2)

private theorem direction_total {α : Type} (f : α → Bool) (xs : List α) :
    total (joint f) (directions xs) = fixed f xs * (fixed f xs - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [directions, total_append, total_map, ih]
    cases hx : f x with
    | false => simp [joint, hx, bit, fixed, total, total_zero]
    | true =>
      have aux (k : Nat) : k + k + k*(k-1) = (1+k)*((1+k)-1) := by
        cases k with
        | zero => decide
        | succ k =>
          simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          omega
      simpa [joint, hx, bit, fixed, total] using aux (fixed f xs)

private theorem total_sublist {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    total f xs ≤ total f ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x h ih => simp only [total]; omega
  | cons_cons x h ih => simp only [total]; omega

private theorem total_mono {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; omega

private theorem strict_at_one {α : Type} (k : α → Nat) (xs : List α)
    (small : ∀ x ∈ xs, k x ≤ 2) (odd : ∃ x ∈ xs, k x % 2 = 1) :
    total (fun x => k x * (k x-1)) xs < total k xs := by
  induction xs with
  | nil => obtain ⟨x,h,_⟩ := odd; simp at h
  | cons x xs ih =>
    have hx := small x (by simp)
    have tail : ∀ y ∈ xs, k y ≤ 2 := fun y hy => small y (by simp [hy])
    have pointwise (j : Nat) (hj : j ≤ 2) : j*(j-1) ≤ j := by
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> decide
    have xle := pointwise (k x) hx
    obtain ⟨z,hz,ho⟩ := odd
    rcases List.mem_cons.mp hz with rfl|ht
    · have xone : k z = 1 := by omega
      have lt := total_mono (fun y => k y*(k y-1)) k xs (fun y hy => pointwise (k y) (tail y hy))
      simp only [total, xone, Nat.sub_self, Nat.mul_zero, Nat.zero_add]; omega
    · have lt := ih tail ⟨z,ht,ho⟩
      simp only [total]; omega

/-- Orbit-stabilizer incidence on roots and one stable orbit of ordered pairs
    forces a row with three fixed roots whenever one row has an odd fixed count. -/
theorem triple_of_stable_pair_orbit {G X : Type} [DecidableEq X]
    (rows : List G) (roots : List X) (orb : List (X × X)) (act : G → X → X)
    (sub : orb.Sublist (directions roots)) (a b : Nat)
    (each_root : ∀ x ∈ roots, total (fun g => bit (decide (act g x = x))) rows = a)
    (each_pair : ∀ p ∈ orb, total (fun g => joint (fun x => decide (act g x = x)) p) rows = b)
    (one_root_mass : roots.length*a = rows.length) (one_pair_mass : orb.length*b = rows.length)
    (odd : ∃ g ∈ rows, fixed (fun x => decide (act g x = x)) roots % 2 = 1) :
    ∃ g ∈ rows, 3 ≤ fixed (fun x => decide (act g x = x)) roots := by
  let k := fun g => fixed (fun x => decide (act g x = x)) roots
  have s₁ : total k rows = rows.length := by
    change total (fun g => total (fun x => bit (decide (act g x = x))) roots) rows = _
    rw [transpose, uniform_total _ _ a each_root, one_root_mass]
  have s₂ : total (fun g => total (joint (fun x => decide (act g x = x))) orb) rows = rows.length := by
    rw [transpose, uniform_total _ _ b each_pair, one_pair_mass]
  have cmp : rows.length ≤ total (fun g => k g*(k g-1)) rows := by
    rw [← s₂]
    apply total_mono
    intro g _
    have hs := total_sublist (joint (fun x => decide (act g x = x))) sub
    rw [direction_total] at hs
    exact hs
  by_cases found : ∃ g ∈ rows, 3 ≤ k g
  · exact found
  · have small : ∀ g ∈ rows, k g ≤ 2 := by
      intro g hg
      by_cases hh : 3 ≤ k g
      · exact False.elim (found ⟨g,hg,hh⟩)
      · omega
    have hlt := strict_at_one k rows small odd
    omega

private theorem total_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem total_perm {α : Type} (f : α → Nat) {xs ys : List α} (hp : xs.Perm ys) :
    total f xs = total f ys := by
  induction hp with
  | nil => rfl
  | cons x h ih => simp [total, ih]
  | swap x y xs => simp only [total]; omega
  | trans h h' ih ih' => exact ih.trans ih'

private theorem point_indicator {X : Type} [DecidableEq X] (z : X) (xs : List X) (h : xs.Nodup) :
    total (fun y => bit (decide (z=y))) xs = (if z ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨not_mem, tail⟩ := List.nodup_cons.mp h
    simp only [total]
    rw [ih tail]
    by_cases z_eq : z=x
    · subst x; simp [bit, not_mem]
    · simp [bit, z_eq]

/-- A translation permutes the coset rows and carries the column for one
    target to the column for another. For group actions use left multiplication
    by an element sending the first target to the second in its orbit. -/
def Transports {G X : Type} (rows : List G) (xs : List X) (act : G → X → X) : Prop :=
  ∀ y ∈ xs, ∀ z ∈ xs, ∃ shift : G → G, (rows.map shift).Perm rows ∧
    ∀ g ∈ rows, ∀ x ∈ xs, (act (shift g) x = z ↔ act g x = y)

/-- An explicit finite-coset form of the single-orbit fixed-point average. -/
theorem fixed_mass_of_translations {G X : Type} [DecidableEq X] (rows : List G)
    (xs : List X) (act : G → X → X) (unique : xs.Nodup) (base : X) (hb : base ∈ xs)
    (closure : ∀ g ∈ rows, ∀ x ∈ xs, act g x ∈ xs) (transport : Transports rows xs act) :
    ∃ a, (∀ x ∈ xs, total (fun g => bit (decide (act g x = x))) rows = a) ∧ xs.length*a=rows.length := by
  let col := fun x y => total (fun g => bit (decide (act g x = y))) rows
  have equi (x y z : X) (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs) : col x y = col x z := by
    obtain ⟨shift, perm, eqv⟩ := transport y hy z hz
    calc col x y = total (fun g => bit (decide (act (shift g) x = z))) rows := by
            apply total_congr; intro g hg; simp [(eqv g hg x hx)]
         _ = total (fun g => bit (decide (act g x = z))) (rows.map shift) := (total_map shift (fun g : G => bit (decide (act g x = z))) rows).symm
         _ = col x z := total_perm _ perm
  have length_col (x : X) (hx : x ∈ xs) : xs.length * col x x = rows.length := by
    calc xs.length * col x x = total (col x) xs :=
             (uniform_total _ _ _ (fun y hy => equi x y x hx hy hx)).symm
         _ = total (fun g => total (fun y => bit (decide (act g x=y))) xs) rows := (transpose _ rows xs).symm
         _ = rows.length*1 := uniform_total _ _ 1 (by
              intro g hg
              rw [point_indicator _ _ unique, if_pos (closure g hg x hx)])
         _ = rows.length := Nat.mul_one _
  refine ⟨col base base, ?_, length_col base hb⟩
  intro x hx
  have pos : 0 < xs.length := by cases xs <;> simp_all
  exact Nat.eq_of_mul_eq_mul_left pos ((length_col x hx).trans (length_col base hb).symm)

/-- A transitive root set and an invariant transitive subset of ordered
    distinct pairs suffice. The input consists of the actual row permutations
    and finite action transports, with no assumed moment or cardinal equations. -/
theorem triple_of_coset_translations {G X : Type} [DecidableEq X]
    (rows : List G) (roots : List X) (orb : List (X × X)) (act : G → X → X)
    (root_unique : roots.Nodup) (pair_unique : orb.Nodup)
    (sub : orb.Sublist (directions roots)) (r : X) (hr : r ∈ roots) (p : X×X) (hp : p ∈ orb)
    (root_closed : ∀ g ∈ rows, ∀ x ∈ roots, act g x ∈ roots)
    (pair_closed : ∀ g ∈ rows, ∀ z ∈ orb, (act g z.1,act g z.2) ∈ orb)
    (root_trans : Transports rows roots act)
    (pair_trans : Transports rows orb (fun g z => (act g z.1,act g z.2)))
    (odd : ∃ g ∈ rows, fixed (fun x => decide (act g x = x)) roots % 2=1) :
    ∃ g ∈ rows, 3 ≤ fixed (fun x => decide (act g x = x)) roots := by
  obtain ⟨a, roots_hit, root_mass⟩ := fixed_mass_of_translations rows roots act root_unique r hr root_closed root_trans
  obtain ⟨b, pairs_hit, pair_mass⟩ := fixed_mass_of_translations rows orb _ pair_unique p hp pair_closed pair_trans
  refine triple_of_stable_pair_orbit rows roots orb act sub a b roots_hit ?_ root_mass pair_mass odd
  intro z hz
  rw [← pairs_hit z hz]
  apply total_congr
  intro g _
  rcases z with ⟨x,y⟩
  by_cases hx : act g x=x <;> by_cases hy : act g y=y <;> simp [joint, bit, hx, hy]

#print axioms triple_of_stable_pair_orbit
#print axioms fixed_mass_of_translations
#print axioms triple_of_coset_translations
end A401119.CosetTriple
