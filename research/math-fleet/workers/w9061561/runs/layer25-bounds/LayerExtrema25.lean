import LayerMinimum24

/-!
The lower-bound argument uses W125's previously checked decimal telescoping
lemma. The upper bound uses the forced alternating prefix of every output
beginning with eleven nines. Both conclusions quantify over the full layer.
-/
namespace A087597.LayerExtrema25

open A087597.LayerMinimum24

private theorem lower_candidates (n x d a b : Nat)
    (hn : n * (n+1) = 2*x) (hx : x < 10^25) (hd : d ≤ 320550130350)
    (ha : a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9)
    (hr : 9*x+a ≤ 10^25*b+10*d ∧ 10^25*b ≤ 9*x+a+10*d) :
    n = 2581988897471 ∨ n = 4472135954999 := by
  have digits : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases digits with h|h|h|h|h|h|h|h|h
  · subst b
    have hl : 1490711984999 < n := by apply index_lt; omega
    have hu : n < 1490711985000 := by apply index_lt; omega
    omega
  · subst b
    have hl : 2108185106778 < n := by apply index_lt; omega
    have hu : n < 2108185106779 := by apply index_lt; omega
    omega
  · subst b
    have hl : 2581988897470 < n := by apply index_lt; omega
    have hu : n < 2581988897472 := by apply index_lt; omega
    omega
  · subst b
    have hl : 2981423969999 < n := by apply index_lt; omega
    have hu : n < 2981423970000 := by apply index_lt; omega
    omega
  · subst b
    have hl : 3333333333332 < n := by apply index_lt; omega
    have hu : n < 3333333333333 := by apply index_lt; omega
    omega
  · subst b
    have hl : 3651483716700 < n := by apply index_lt; omega
    have hu : n < 3651483716701 := by apply index_lt; omega
    omega
  · subst b
    have hl : 3944053188732 < n := by apply index_lt; omega
    have hu : n < 3944053188733 := by apply index_lt; omega
    omega
  · subst b
    have hl : 4216370213557 < n := by apply index_lt; omega
    have hu : n < 4216370213558 := by apply index_lt; omega
    omega
  · subst b
    have hl : 4472135954998 < n := by apply index_lt; omega
    have hu : n < 4472135955000 := by apply index_lt; omega
    omega

private theorem lower_screen (n : Nat) (lo : 10^24 ≤ tri n) (hi : tri n < 10^25)
    (small : transform 24 (tri n) ≤ 320550130350) :
    n = 2581988897471 ∨ n = 4472135954999 := by
  have hr := telescoping 24 (tri n) hi
  rw [topWeight_eq] at hr
  apply lower_candidates n (tri n) (transform 24 (tri n)) ((tri n)%10) ((tri n)/10^24)
  · exact product_twice n
  · exact hi
  · exact small
  · omega
  · omega
  · exact hr

theorem minimum (n : Nat) (lo : 10^24 ≤ tri n) (hi : tri n < 10^25) :
    320550130350 ≤ transform 24 (tri n) ∧
    (transform 24 (tri n) = 320550130350 ↔ n = 4472135954999) := by
  by_cases small : transform 24 (tri n) ≤ 320550130350
  · rcases lower_screen n lo hi small with h|h <;> subst n <;> decide
  · have different : n ≠ 4472135954999 := by
      intro h
      subst n
      exact small (by decide)
    omega

private theorem edge_lt_ten (x : Nat) :
    difference (x%10) ((x/10)%10) < 10 := by
  have h₀ := Nat.mod_lt x (by decide : 0 < 10)
  have h₁ := Nat.mod_lt (x/10) (by decide : 0 < 10)
  unfold difference
  omega

private theorem transform_bound (k x : Nat) : transform k x < 10^k := by
  induction k generalizing x with
  | zero => simp [transform]
  | succ k ih =>
    have h := ih (x/10)
    have edge := edge_lt_ten x
    rw [transform, Nat.pow_succ]
    omega

private theorem drop_one (k x : Nat) :
    transform (k+1) x / 10 = transform k (x/10) := by
  have h := edge_lt_ten x
  rw [transform]
  omega

private theorem drop_digits (k j x : Nat) :
    transform (k+j) x / 10^j = transform k (x/10^j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    calc
      transform (k+(j+1)) x / 10^(j+1) =
          (transform ((k+j)+1) x / 10) / 10^j := by
            simp only [Nat.div_div_eq_div_mul, Nat.pow_succ] <;> ac_rfl
      _ = transform k ((x/10)/10^j) := by rw [drop_one, ih]
      _ = transform k (x/10^(j+1)) := by
            simp only [Nat.div_div_eq_div_mul, Nat.pow_succ] <;> ac_rfl

private theorem split_nines (k r x : Nat) (h : transform (k+1) x = 10*r+9) :
    x%10 + (x/10)%10 = 9 ∧ ((x/10)%10 = 0 ∨ (x/10)%10 = 9) ∧
    transform k (x/10) = r := by
  have ht := edge_lt_ten x
  rw [transform] at h
  have edge : difference (x%10) ((x/10)%10) = 9 := by omega
  have rest : transform k (x/10) = r := by omega
  have h₀ := Nat.mod_lt x (by decide : 0 < 10)
  have h₁ := Nat.mod_lt (x/10) (by decide : 0 < 10)
  unfold difference at edge
  exact ⟨by omega, by omega, rest⟩

private theorem alternating_prefix (p : Nat) (lo : 10^11 ≤ p) (hi : p < 10^12)
    (h0 : transform 11 p = 99999999999) : p = 909090909090 := by
  let x1 := p / 10
  let x2 := x1 / 10
  let x3 := x2 / 10
  let x4 := x3 / 10
  let x5 := x4 / 10
  let x6 := x5 / 10
  let x7 := x6 / 10
  let x8 := x7 / 10
  let x9 := x8 / 10
  let x10 := x9 / 10
  let x11 := x10 / 10
  obtain ⟨sum0, _, h1⟩ := split_nines 10 9999999999 p h0
  obtain ⟨sum1, _, h2⟩ := split_nines 9 999999999 x1 h1
  obtain ⟨sum2, _, h3⟩ := split_nines 8 99999999 x2 h2
  obtain ⟨sum3, _, h4⟩ := split_nines 7 9999999 x3 h3
  obtain ⟨sum4, _, h5⟩ := split_nines 6 999999 x4 h4
  obtain ⟨sum5, _, h6⟩ := split_nines 5 99999 x5 h5
  obtain ⟨sum6, _, h7⟩ := split_nines 4 9999 x6 h6
  obtain ⟨sum7, _, h8⟩ := split_nines 3 999 x7 h7
  obtain ⟨sum8, _, h9⟩ := split_nines 2 99 x8 h8
  obtain ⟨sum9, _, h10⟩ := split_nines 1 9 x9 h9
  obtain ⟨sum10, last_digit, _⟩ := split_nines 0 0 x10 h10
  have top : 1 ≤ x11 ∧ x11 < 10 := by
    dsimp only [x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1]
    omega
  have topmod := Nat.mod_eq_of_lt top.2
  have division0 := Nat.mod_add_div p 10
  have division1 := Nat.mod_add_div x1 10
  have division2 := Nat.mod_add_div x2 10
  have division3 := Nat.mod_add_div x3 10
  have division4 := Nat.mod_add_div x4 10
  have division5 := Nat.mod_add_div x5 10
  have division6 := Nat.mod_add_div x6 10
  have division7 := Nat.mod_add_div x7 10
  have division8 := Nat.mod_add_div x8 10
  have division9 := Nat.mod_add_div x9 10
  have division10 := Nat.mod_add_div x10 10
  omega

private theorem upper_screen (n : Nat) (lo : 10^24 ≤ tri n) (hi : tri n < 10^25)
    (large : 999999999996663965830165 ≤ transform 24 (tri n)) :
    n = 4264014327110 ∨ n = 4264014327111 := by
  have total := transform_bound 24 (tri n)
  have cut := drop_digits 11 13 (tri n)
  have hh : transform 11 (tri n / 10^13) = 99999999999 := by omega
  have prefix := alternating_prefix (tri n / 10^13) (by omega) (by omega) hh
  have product := product_twice n
  have hl : 4264014327109 < n := by apply index_lt; omega
  have hu : n < 4264014327112 := by apply index_lt; omega
  omega

theorem maximum (n : Nat) (lo : 10^24 ≤ tri n) (hi : tri n < 10^25) :
    transform 24 (tri n) ≤ 999999999996663965830165 ∧
    (transform 24 (tri n) = 999999999996663965830165 ↔ n = 4264014327111) := by
  by_cases large : 999999999996663965830165 ≤ transform 24 (tri n)
  · rcases upper_screen n lo hi large with h|h <;> subst n <;> decide
  · have different : n ≠ 4264014327111 := by
      intro h
      subst n
      exact large (by decide)
    omega

theorem attained :
    tri 4472135954999 = 9999999999999644944522500 ∧
    transform 24 (tri 4472135954999) = 320550130350 ∧
    tri 4264014327111 = 9090909090906069061966716 ∧
    transform 24 (tri 4264014327111) = 999999999996663965830165 := by decide

#print axioms minimum
#print axioms maximum
#print axioms attained

end A087597.LayerExtrema25
