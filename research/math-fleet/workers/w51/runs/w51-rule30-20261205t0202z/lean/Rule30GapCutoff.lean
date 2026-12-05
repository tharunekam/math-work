import Rule30GapInstances

/-! An eventually periodic singleton clock must disagree with every concatenation
of legal padded pulses that covers one full period. -/

namespace W51.RankedMixture.Physical

private theorem shift_mod {x y p : ℕ} (h : x%p = y%p) (a : ℕ) :
    (x+a)%p = (y+a)%p := by
  rw [Nat.add_mod x a, Nat.add_mod y a, h]

private theorem clock_mod (word : ℕ → Bool) (p : ℕ) (h : ∀ n, word (n+p) = word n) (n : ℕ) :
    word n = word (n%p) := by
  have lift (x m : ℕ) : word (x+p*m) = word x := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [Nat.mul_succ, ←Nat.add_assoc, h] using ih
  conv_lhs => rw [←Nat.mod_add_div n p]
  exact lift _ _

private theorem cut_contains (g : ℕ → ℕ) (B p : ℕ) (bound : p ≤ cut g B) :
    (∃ d ≤ B, cut g d = p) ∨
    ∃ b < B, ∃ v, 0 < v ∧ v < 6+g b ∧ p = cut g b+v := by
  induction B with
  | zero => exact Or.inl ⟨0, le_rfl, (Nat.le_zero.mp bound).symm⟩
  | succ B ih =>
    by_cases before : p ≤ cut g B
    · rcases ih before with ⟨d, hd, he⟩ | ⟨b, hb, v, hv, hj, he⟩
      · exact Or.inl ⟨d, by omega, he⟩
      · exact Or.inr ⟨b, by omega, v, hv, hj, he⟩
    · by_cases ending : cut g (B+1) = p
      · exact Or.inl ⟨B+1, le_rfl, ending⟩
      · change p ≤ cut g B + (6+g B) at bound
        change cut g B + (6+g B) ≠ p at ending
        exact Or.inr ⟨B, by omega, p-cut g B, by omega, by omega, by omega⟩

private theorem cycle_cuts (g : ℕ → ℕ) (d p : ℕ) (hd : 0<d) (endcut : cut g d = p)
    (k : ℕ) : cut (fun b => g (b%d)) k % p = cut g (k%d) % p := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    let r := k%d
    have hr : r < d := Nat.mod_lt _ hd
    have advance : (r+1)%d = (k+1)%d := shift_mod (Nat.mod_mod k d) 1
    change (cut (fun b => g (b%d)) k + (6 + g r))%p = cut g ((k+1)%d)%p
    have next := shift_mod ih (6+g r)
    change (cut (fun b => g (b%d)) k + (6 + g r))%p = cut g (r+1)%p at next
    rw [next, ←advance]
    by_cases wrap : r+1 = d
    · have folded : cut g (r+1) = p := (congrArg (cut g) wrap).trans endcut
      have reset : (r+1)%d = 0 := by rw [wrap, Nat.mod_self]
      rw [reset, folded]
      simp [cut]
    · rw [Nat.mod_eq_of_lt (by omega : r+1 < d)]

private theorem core_starts_at_cut (T B p : ℕ) (g : ℕ → ℕ) (hB : 0 < B)
    (bounded : p ≤ cut g B) (white : ∀ b < B, 7 ≤ g b)
    (per : ∀ j, Rule30.centerColumn (T+(j+p)) = Rule30.centerColumn (T+j))
    (seen : ∀ b < B, ∀ j < 6+g b, Rule30.centerColumn (T+cut g b+j) = pulse j) :
    ∃ d ≤ B, cut g d = p := by
  rcases cut_contains g B p bounded with ends | ⟨b, hb, v, hv, inside, place⟩
  · exact ends
  · have align (j : ℕ) (small : j < 6) (fits : v+j < 6+g b) : pulse (v+j) = pulse j := by
      have first := seen 0 hB j (by omega)
      have second := seen b hb (v+j) fits
      have phase := per j
      have time : T+cut g b+(v+j) = T+(j+p) := by omega
      rw [time, phase] at second
      have initial : Rule30.centerColumn (T+j) = pulse j := by
        simpa only [cut, Nat.add_zero] using first
      exact second.symm.trans initial
    have bit := align 0 (by decide) (by omega)
    have member : v=0 ∨ v=2 ∨ v=4 ∨ v=5 := by simpa [pulse] using bit
    have gap := white b hb
    rcases member with h | h | h | h
    · omega
    · subst v
      exact ((by decide : pulse (2+3) ≠ pulse 3) (align 3 (by decide) (by omega))).elim
    · subst v
      exact ((by decide : pulse (4+1) ≠ pulse 1) (align 1 (by decide) (by omega))).elim
    · subst v
      exact ((by decide : pulse (5+2) ≠ pulse 2) (align 2 (by decide) (by omega))).elim

/-- If the true center has period p after T, every concatenation of complete
`101011` blocks with at least seven whites that covers p ticks must already
disagree with the true center within those blocks. -/
theorem mismatch_by_one_period (T p B : ℕ) (g : ℕ → ℕ) (hp : 0 < p)
    (period : ∀ j, Rule30.centerColumn (T+(j+p)) = Rule30.centerColumn (T+j))
    (white : ∀ b < B, 7 ≤ g b) (long : p ≤ cut g B) :
    ∃ b < B, ∃ j < 6+g b, Rule30.centerColumn (T+cut g b+j) ≠ pulse j := by
  by_contra! seen
  have hB : 0<B := by
    by_contra! hz
    have z : B=0 := by omega
    subst B
    simp [cut] at long
    omega
  obtain ⟨d, hdB, ending⟩ := core_starts_at_cut T B p g hB long white period seen
  have hd : 0<d := by
    by_contra! hz
    have z : d=0 := by omega
    subst d
    simp [cut] at ending
    omega
  let rep (b : ℕ) := g (b%d)
  apply excludes_periodic_gaps T d rep hd (fun b => white _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) hdB))
    (fun b => by simp [rep])
  intro b j hj
  have elapsed := shift_mod (cycle_cuts g d p hd ending b) j
  let word (k : ℕ) := Rule30.centerColumn (T+k)
  have same : word (cut rep b+j) = word (cut g (b%d)+j) :=
    (clock_mod word p period _).trans ((congrArg word elapsed).trans (clock_mod word p period _).symm)
  have physical : word (cut g (b%d)+j) = pulse j := by
    simpa only [word, Nat.add_assoc] using seen (b%d) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) hdB) j hj
  simpa only [word, Nat.add_assoc] using same.trans physical

/-- Thirteen times the block count suffices uniformly over every choice of padding. -/
theorem mismatch_of_block_count (T p B : ℕ) (g : ℕ → ℕ) (hp : 0 < p)
    (period : ∀ j, Rule30.centerColumn (T+(j+p)) = Rule30.centerColumn (T+j))
    (white : ∀ b < B, 7 ≤ g b) (many : p ≤ 13*B) :
    ∃ b < B, ∃ j < 6+g b, Rule30.centerColumn (T+cut g b+j) ≠ pulse j := by
  have lower (b : ℕ) (hb : b≤B) : 13*b ≤ cut g b := by
    induction b with
    | zero => simp [cut]
    | succ b ih =>
      have w := white b (by omega)
      have prev := ih (by omega)
      change 13*(b+1) ≤ cut g b + (6+g b)
      omega
  exact mismatch_by_one_period T p B g hp period white (many.trans (lower B le_rfl))

end W51.RankedMixture.Physical
