import Init

namespace NativeVector447

def digits : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, s, a, b => (a % 3 + s*(b % 3)) % 3 + 3*digits n s (a/3) (b/3)

def plus := digits 7 1
def minus := digits 7 2
def rep (x : Nat) := min x (minus 0 x)

def Arms (d t p : Nat) : Prop :=
  p = d ∨ p = rep (plus d t) ∨ p = rep (minus d t)

instance (d t p : Nat) : Decidable (Arms d t p) := by unfold Arms; infer_instance

/-- A native vector plane has three disjoint signed long orbits.
A long orbit through d has the three projective arms d,d+t,d-t.
The first-coordinate proof below uses only the explicit three arms.
All direction coordinates below use their canonical projective lifts. -/
structure LocalHosts (D : Nat → Nat) where
  Host : Type
  member : Host → Nat → Prop
  tag : Host → Nat → Fin 3
  add_mem : ∀ h a b, member h a → member h b → member h (rep (plus a b))
  host : ∀ d t, D d = t → t ≠ 0 →
    ∃ h, member h (rep t) ∧ ∀ p, Arms d t p → member h p
  unique : ∀ h g d, D d ≠ 0 → member h d → member g d → h = g
  hole : ∀ d t, D d = t → t ≠ 0 → D (rep t) ≠ 0
  block : ∀ h a b, member h a → member h b → D a ≠ 0 → D b ≠ 0 →
    tag h a = tag h b → Arms a (D a) b

private theorem head_mod (n s a b : Nat) :
    digits (n+1) s a b % 3 = (a % 3 + s*(b%3)) % 3 := by
  change ((a%3+s*(b%3))%3 + 3*digits n s (a/3) (b/3))%3 = _
  rw [Nat.add_mod]
  simp

private theorem invert_two :
    ∀ b : Fin 3, (2*b.val)%3 = 0 ↔ b.val = 0 := by decide

/-- Canonicalization by either ternary sign preserves the zero set of
the first coordinate. -/
theorem first_digit_zero (x : Nat) : rep x %3 = 0 ↔ x %3 = 0 := by
  unfold rep
  by_cases h : x ≤ minus 0 x
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    change digits (6+1) 2 0 x %3 = 0 ↔ x %3 = 0
    rw [head_mod]
    simpa using (invert_two ⟨x%3, Nat.mod_lt _ (by decide)⟩)

/-- Each other arm of a long family on a direction with first coordinate
zero has first coordinate zero exactly when the signed total does. -/
theorem other_arm_first_digit (a t x : Nat) (ha : a%3 = 0)
    (different : x ≠ a) (arm : Arms a t x) : x%3 = 0 ↔ t%3 = 0 := by
  rcases arm with h | h | h
  · exact False.elim (different h)
  · rw [h,first_digit_zero]
    change digits (6+1) 1 a t %3 = 0 ↔ t%3 = 0
    rw [head_mod,ha]
    simp
  · rw [h,first_digit_zero]
    change digits (6+1) 2 a t %3 = 0 ↔ t%3 = 0
    rw [head_mod,ha]
    simpa using (invert_two ⟨t%3, Nat.mod_lt _ (by decide)⟩)

theorem remaining_color :
    ∀ a b x y : Fin 3, a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y := by
  decide

theorem direction_geometry :
    rep 1469 = 748 ∧ rep (plus 47 447) = 467 ∧
    rep (plus 765 447) = 1212 ∧
    rep (plus 765 1212) = 1299 ∧ rep (minus 765 1212) = 447 := by decide

/-- The native line on 47,748,785 has signed total 765.
Under the proposed second orbit both planes contain nonshort 748.
The separate signed and short obstructions force 467,765,1212 to
occupy the one remaining long orbit, but those directions are noncollinear. -/
theorem signed447_ne_1469 (D : Nat → Nat) (G : LocalHosts D)
    (native47 : D 47 = 765) (native748 : D 748 = 765)
    (nonshort1212 : D 1212 ≠ 0)
    (incompatible : ¬ (D 447 = 1469 ∧ D 467 = 0)) :
    D 447 ≠ 1469 := by
  intro proposed
  have n47 : D 47 ≠ 0 := by rw [native47]; decide
  have n748 : D 748 ≠ 0 := by rw [native748]; decide
  have n447 : D 447 ≠ 0 := by rw [proposed]; decide
  have n467 : D 467 ≠ 0 := fun h => incompatible ⟨proposed, h⟩
  have n765 : D 765 ≠ 0 := G.hole 47 765 native47 (by decide)
  obtain ⟨H, h765, first⟩ := G.host 47 765 native47 (by decide)
  obtain ⟨J, j748, second⟩ := G.host 447 1469 proposed (by decide)
  have h47 : G.member H 47 := first 47 (by decide)
  have h748 : G.member H 748 := first 748 (by decide)
  have same : H = J := G.unique H J 748 n748 h748 j748
  subst J
  have h447 : G.member H 447 := second 447 (by decide)
  have h467 : G.member H 467 := G.add_mem H 47 447 h47 h447
  have h1212 : G.member H 1212 := G.add_mem H 765 447 h765 h447
  have apart (a b t : Nat) (ha : G.member H a) (hb : G.member H b)
      (na : D a ≠ 0) (nb : D b ≠ 0) (atot : D a = t)
      (outside : ¬ Arms a t b) : G.tag H a ≠ G.tag H b := by
    intro shared
    have mem := G.block H a b ha hb na nb shared
    rw [atot] at mem
    exact outside mem
  have hAB := apart 47 447 765 h47 h447 n47 n447 native47 (by decide)
  have firstTag (x : Nat) (hx : G.member H x) (nx : D x ≠ 0)
      (out1 : ¬ Arms 47 765 x) (out2 : ¬ Arms 447 1469 x) :
      G.tag H 765 = G.tag H x := by
    apply remaining_color (G.tag H 47) (G.tag H 447) _ _ hAB
    · exact apart 47 765 765 h47 h765 n47 n765 native47 (by decide)
    · exact apart 447 765 1469 h447 h765 n447 n765 proposed (by decide)
    · exact apart 47 x 765 h47 hx n47 nx native47 out1
    · exact apart 447 x 1469 h447 hx n447 nx proposed out2
  have arm1212 := G.block H 765 1212 h765 h1212 n765 nonshort1212
    (firstTag 1212 h1212 nonshort1212 (by decide) (by decide))
  have arm467 := G.block H 765 467 h765 h467 n765 n467
    (firstTag 467 h467 n467 (by decide) (by decide))
  have zeroTotal := (other_arm_first_digit 765 (D 765) 1212 (by decide) (by decide) arm1212).mp (by decide)
  have zero467 := (other_arm_first_digit 765 (D 765) 467 (by decide) (by decide) arm467).mpr zeroTotal
  exact (by decide : ¬ (467 % 3 = 0)) zero467

end NativeVector447

#print axioms NativeVector447.first_digit_zero
#print axioms NativeVector447.other_arm_first_digit
#print axioms NativeVector447.remaining_color
#print axioms NativeVector447.direction_geometry
#print axioms NativeVector447.signed447_ne_1469
