import SeedResidues

namespace FourFactors

open SeedResidues

theorem base_mod_three : base % 3 = 1 := by
  unfold base
  have small : squareMod 53 3 18 = 1 := by decide +kernel
  exact Eq.trans (squareMod_eq 53 3 18).symm small

private theorem two_lt_base : 2 < base := by
  have positive : 0 < pure + 1 := by omega
  have hp := Nat.le_of_dvd positive pure_next
  have he := pure_even
  omega

private theorem triple_split_at (a : Nat) (ha : 2 ≤ a) :
    a * (a - 1) + 1 = (a + 1) * (a - 2) + 3 := by
  rw [show a - 1 = (a - 2) + 1 by omega, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_one, Nat.one_mul]
  omega

/-- A common divisor divides three, while the doubled pure factor is two modulo three. -/
theorem common_divisor_eq_one {d : Nat} (hp : d ∣ pure) (ht : d ∣ triple) : d = 1 := by
  have hsum : d ∣ base + 1 := pure_even ▸ Nat.dvd_mul_left_of_dvd hp 2
  have hprod := Nat.dvd_mul_right_of_dvd hsum (base - 2)
  have split : triple = (base + 1) * (base - 2) + 3 := triple_split_at base (Nat.le_of_lt two_lt_base)
  have d3 : d ∣ 3 := (Nat.dvd_add_iff_right hprod).mpr (split ▸ ht)
  have ub := Nat.le_of_dvd (by decide : 0 < 3) d3
  have nonzero : d ≠ 0 := by
    intro h
    subst d
    exact (by decide : ¬ 0 ∣ 3) d3
  have notTwo : d ≠ 2 := by
    intro h
    subst d
    exact (by decide : ¬ 2 ∣ 3) d3
  have notThree : d ≠ 3 := by
    intro h
    subst d
    have hz := Nat.mod_eq_zero_of_dvd hsum
    have ho := base_mod_three
    omega
  omega

private theorem mem_dvd_product {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hx) _

private theorem prod_filter_one (xs : List Nat) :
    (xs.filter (fun x => x != 1)).prod = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = 1
    · subst x
      simp [ih]
    · simp [eq, ih]

private theorem two_nonunits {v : Nat} (hv : 1 < v) (xs : List Nat)
    (nodup : xs.Nodup) (prod : xs.prod = v) (proper : ∀ p ∈ xs, p ≠ v) :
    ∃ p ∈ xs, ∃ q ∈ xs, p ≠ q ∧ p ≠ 1 ∧ q ≠ 1 := by
  let ys := xs.filter (fun x => x != 1)
  have liftMem {p : Nat} (h : p ∈ ys) : p ∈ xs ∧ p ≠ 1 := by
    simpa [ys] using List.mem_filter.mp h
  obtain ⟨p, hp, q, hq, hne⟩ := two_factors hv ys (nodup.filter _)
    ((prod_filter_one xs).trans prod) (fun p hp => proper p (liftMem hp).1)
  exact ⟨p, (liftMem hp).1, q, (liftMem hq).1, hne, (liftMem hp).2, (liftMem hq).2⟩

private theorem one_lt_pure : 1 < pure := by
  have := pure_even
  have := two_lt_base
  omega

private theorem one_lt_triple : 1 < triple := by
  have ha := two_lt_base
  have hp := Nat.mul_pos (by omega : 0 < base) (by omega : 0 < base - 1)
  unfold triple
  omega

/-- Each proper squarefree factor list contributes two distinct nonunit factors.
The four witnesses are pairwise different, including across the two lists. -/
theorem four_factors (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup)
    (px : xs.prod = pure) (py : ys.prod = triple)
    (properX : ∀ p ∈ xs, p ≠ pure) (properY : ∀ p ∈ ys, p ≠ triple) :
    ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ ys, ∃ d ∈ ys,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha, b, hb, hab, ha1, hb1⟩ := two_nonunits one_lt_pure xs hx px properX
  obtain ⟨c, hc, d, hd, hcd, _, _⟩ := two_nonunits one_lt_triple ys hy py properY
  have separate {p q : Nat} (hp : p ∈ xs) (hq : q ∈ ys) (hn : p ≠ 1) : p ≠ q := by
    intro eq
    subst q
    exact hn (common_divisor_eq_one (px ▸ mem_dvd_product hp) (py ▸ mem_dvd_product hq))
  exact ⟨a, ha, b, hb, c, hc, d, hd, hab, separate ha hc ha1, separate ha hd ha1,
    separate hb hc hb1, separate hb hd hb1, hcd⟩

end FourFactors
