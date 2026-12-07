import W868Draft.CayleyRootBalance
import W868Draft.KomjathClique

namespace W868.KomjathClique

universe u v

/-- The integer encoded by a list of token ages, with base B. -/
private def mass (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: xs => B^i + mass B xs

private def tally (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: xs => (if p = i then 1 else 0) + tally p xs

private def lower : List ℕ → List ℕ
  | [] => []
  | 0 :: xs => lower xs
  | (i+1) :: xs => i :: lower xs

private theorem tally_le (p : ℕ) (xs : List ℕ) : tally p xs ≤ xs.length := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp only [tally, List.length_cons]; split <;> omega

private theorem lower_le (xs : List ℕ) : (lower xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih => cases x <;> simp only [lower, List.length_cons] <;> omega

private theorem tally_lower (p : ℕ) (xs : List ℕ) :
    tally p (lower xs) = tally (p+1) xs := by
  induction xs with
  | nil => simp [lower, tally]
  | cons x xs ih => cases x <;> simp [lower, tally, ih]

private theorem mass_split (B : ℕ) (xs : List ℕ) :
    mass B xs = tally 0 xs + B * mass B (lower xs) := by
  induction xs with
  | nil => simp [mass, tally, lower]
  | cons x xs ih =>
    cases x with
    | zero => simp [mass, tally, lower, ih, Nat.add_assoc]
    | succ x => simp only [mass, tally, lower, Nat.zero_ne_add_one, ite_false, Nat.zero_add]
                rw [ih, pow_succ]
                ring

private theorem tally_zero {B : ℕ} {xs ys : List ℕ}
    (hx : xs.length < B) (hy : ys.length < B) (eq : mass B xs = mass B ys) :
    tally 0 xs = tally 0 ys := by
  have xsmall := (tally_le 0 xs).trans_lt hx
  have ysmall := (tally_le 0 ys).trans_lt hy
  have hm := congrArg (fun z : ℕ => z % B) eq
  rw [mass_split B xs, mass_split B ys] at hm
  simpa [Nat.add_mod, Nat.mod_eq_of_lt xsmall, Nat.mod_eq_of_lt ysmall] using hm

/-- Bounded base-B expansions agree at each digit. Repeated exponents are allowed. -/
private theorem tally_of_mass {B : ℕ} (positive : 0 < B) (p : ℕ) {xs ys : List ℕ}
    (hx : xs.length < B) (hy : ys.length < B) (eq : mass B xs = mass B ys) :
    tally p xs = tally p ys := by
  induction p generalizing xs ys with
  | zero => exact tally_zero hx hy eq
  | succ p ih =>
    have hzero := tally_zero hx hy eq
    rw [mass_split B xs, mass_split B ys, hzero] at eq
    have smaller := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq)
    simpa only [tally_lower] using
      ih ((lower_le xs).trans_lt hx) ((lower_le ys).trans_lt hy) smaller

def weight (B i : ℕ) : ℕ := B^(i+1)
def gap (B a b : ℕ) : ℤ := (weight B a : ℤ) - weight B b

/-- The possible +1 error in an interlacing triangle disappears for multiples of B. -/
theorem no_carry {B a b c : ℕ} (base : 2 ≤ B) (da : B ∣ a) (db : B ∣ b)
    (dc : B ∣ c) (h : c = a+b ∨ c = a+b+1) : c = a+b := by
  rcases h with h | h
  · exact h
  · rw [h] at dc
    have one : B ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_add da db)).mpr dc
    have bound := Nat.le_of_dvd (by decide : 0 < 1) one
    omega

/-- Natural distance arithmetic forces precisely a common head or a common tail.
This uses the separately checked three-root balance theorem at exponent four. -/
theorem natural_fork {B a b c d i j : ℕ} (base : 4 ≤ B)
    (ab : a ≠ b) (cd : c ≠ d) (ij : i ≠ j)
    (eq : gap B a b - gap B c d = gap B i j) :
    (a = c ∧ i = d ∧ j = b) ∨ (b = d ∧ i = a ∧ j = c) := by
  have raw : weight B a + weight B d + weight B j = weight B b + weight B c + weight B i := by
    unfold gap at eq
    omega
  have enc : mass B [a+1, d+1, j+1] = mass B [b+1, c+1, i+1] := by
    simpa [mass, weight, Nat.add_assoc] using raw
  have bal : W868.CayleyRootBalance.balanced 4 a b d c j i := by
    intro p
    have hc := tally_of_mass (by omega : 0 < B) (p+1)
      (xs := [a+1,d+1,j+1]) (ys := [b+1,c+1,i+1]) (by simp; omega) (by simp; omega) enc
    have same : W868.CayleyRootBalance.count p a d j = W868.CayleyRootBalance.count p b c i := by
      simpa [tally, W868.CayleyRootBalance.count, W868.CayleyRootBalance.hit, Nat.add_assoc] using hc
    exact congrArg (fun n => n % 4) same
  rcases W868.CayleyRootBalance.balanced_large (by decide : 4 ≤ 4) ab cd.symm ij.symm bal with
    ⟨ac, di, jb⟩ | ⟨ai, db, jc⟩
  · exact Or.inl ⟨ac, di.symm, jb⟩
  · exact Or.inr ⟨db.symm, ai.symm, jc⟩

/-- A family of anchored distance labels with all pair differences represented
by edges projects to a clique in the original graph. The two alternatives
are exactly the global sign in the corrected clique-reflection statement. -/
theorem reflect_offsets {J : Type u} {V : Type v} {B : ℕ} (base : 4 ≤ B)
    (G : SimpleGraph V) (index : V ↪ ℕ) (pos neg : J → V) (q : J)
    (rays : ∀ i, G.Adj (pos i) (neg i))
    (pairs : ∀ i j, i ≠ j → ∃ a b, G.Adj a b ∧
      gap B (index (pos i)) (index (neg i)) - gap B (index (pos j)) (index (neg j)) =
      gap B (index a) (index b)) :
    ((∀ i, pos i = pos q) ∧ CompleteMap G (fan (pos q) neg)) ∨
    ((∀ i, neg i = neg q) ∧ CompleteMap G (fan (neg q) pos)) := by
  apply signed_fan G pos neg q rays
  intro i j ij
  obtain ⟨a, b, edge, eq⟩ := pairs i j ij
  rcases natural_fork base
      (fun h => (rays i).ne (index.injective h))
      (fun h => (rays j).ne (index.injective h))
      (fun h => edge.ne (index.injective h)) eq with ⟨p, ra, rb⟩ | ⟨p, ra, rb⟩
  · obtain ⟨rfl, rfl⟩ := And.intro (index.injective ra) (index.injective rb)
    exact Or.inl ⟨index.injective p, edge.symm⟩
  · obtain ⟨rfl, rfl⟩ := And.intro (index.injective ra) (index.injective rb)
    exact Or.inr ⟨index.injective p, edge⟩

theorem base_dvd_offset {B d a b : ℕ} (eq : (d : ℤ) = gap B a b) : B ∣ d := by
  have divides (k : ℕ) : (B : ℤ) ∣ (weight B k : ℤ) := by
    refine ⟨((B^k : ℕ) : ℤ), ?_⟩
    simp only [weight, pow_succ, Nat.cast_mul]
    ring
  have hd : (B : ℤ) ∣ (d : ℤ) := by
    rw [eq, gap]
    exact dvd_sub (divides a) (divides b)
  exact_mod_cast hd

/-- Clique reflection from actual interlacing inequalities. The ordered index
type J enumerates the nonanchor vertices by increasing minimum. The last
inequality is the room needed in the common anchor tuple for Lemma 9. -/
theorem interlaced_reflection {J : Type u} [LinearOrder J] {V : Type v}
    {A : Type*} [LinearOrder A] {B t : ℕ} (base : 4 ≤ B)
    (G : SimpleGraph V) (index : V ↪ ℕ) (pos neg : J → V) (q : J)
    (anchor : ℕ → A) (mx : Monotone anchor) (row : J → ℕ → A) (rank : J → ℕ)
    (rays : ∀ i, G.Adj (pos i) (neg i))
    (val : ∀ i, (rank i : ℤ) = gap B (index (pos i)) (index (neg i)))
    (radial : ∀ i, Interlaces t (rank i) anchor (row i))
    (inside : ∀ i, rank i + 1 < t)
    (roles : ∀ i j, i < j → ∃ (d : ℕ) (a b : _), G.Adj a b ∧ (d : ℤ) = gap B (index a) (index b) ∧
      Interlaces t d (row i) (row j) ∧ rank i + d + 2 < t) :
    ((∀ i, pos i = pos q) ∧ CompleteMap G (fan (pos q) neg)) ∨
    ((∀ i, neg i = neg q) ∧ CompleteMap G (fan (neg q) pos)) := by
  have forward (i j : J) (ij : i < j) : ∃ a b, G.Adj a b ∧
      (rank j : ℤ) - (rank i : ℤ) = gap B (index a) (index b) := by
    obtain ⟨d, a, b, edge, deq, close, room⟩ := roles i j ij
    have hsum := no_carry (by omega : 2 ≤ B) (base_dvd_offset (val i))
      (base_dvd_offset deq) (base_dvd_offset (val j))
      (offset_add_or_succ mx room (inside j) (radial i) close (radial j))
    have hdiff : (rank j : ℤ) - (rank i : ℤ) = (d : ℤ) := by omega
    exact ⟨a, b, edge, hdiff.trans deq⟩
  apply reflect_offsets base G index pos neg q rays
  intro i j ij
  rcases lt_or_gt_of_ne ij with lt | gt
  · obtain ⟨a, b, edge, eq⟩ := forward i j lt
    refine ⟨b, a, edge.symm, ?_⟩
    rw [← val i, ← val j]
    unfold gap at eq ⊢
    omega
  · obtain ⟨a, b, edge, eq⟩ := forward j i gt
    exact ⟨a, b, edge, by simpa only [← val i, ← val j] using eq⟩

#print axioms no_carry
#print axioms natural_fork
#print axioms reflect_offsets
#print axioms base_dvd_offset
#print axioms interlaced_reflection

end W868.KomjathClique
