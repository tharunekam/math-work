import Init

/-!
# Uniform prime-three columns for the Sun fixed-input sieve

The same columns work for every feasible first exponent b ≥ 2. They are
selected using only the fixed input modulo 27 and the second coefficient.
The length is exactly two or nine, and the residual has either no factor
of 3 or exactly two factors of 3. The explicit bound on the offset prevents
truncated natural subtraction from changing the congruence.

Original finite-sieve mathematics: sess-20261208-1450-91c7b2.
Uniform-column formalization: sess-20261210-0037-a639.
The other prime classes and the registered conjecture are separate.
-/

namespace SunThreeColumnsA639

/-- The residue of the difference from the second offset, for t = n % 27. -/
def residue (t β d : Nat) : Nat :=
  (t + 27 - (β * 25 ^ d) % 27) % 27

/-- The residue criterion for valuation zero or two. -/
def clears (x : Nat) : Bool :=
  decide (x % 3 ≠ 0 ∨ (x % 9 = 0 ∧ x ≠ 0))

/-- A common list for the entire first-exponent window. -/
def columns (n β : Nat) : List Nat :=
  (List.range 9).filter (fun d => clears (residue (n % 27) β d))

/-- Every listed second exponent is in the original nine-column window. -/
theorem column_lt {n β d : Nat} (hd : d ∈ columns n β) : d < 9 :=
  List.mem_range.mp (List.mem_filter.mp hd).1

/-- The list counts genuine, distinct second exponents. -/
theorem columns_nodup (n β : Nat) : (columns n β).Nodup := by
  exact List.nodup_range.filter _

set_option maxHeartbeats 4000000 in
private theorem count_residues (β : Nat) (hβ : β = 1 ∨ β = 4) :
    ∀ t : Fin 27,
      ((List.range 9).filter (fun d => clears (residue t.val β d))).length =
        if t.val % 3 = 1 then 2 else 9 := by
  rcases hβ with rfl | rfl <;> decide +kernel

/-- There are two usable columns at inputs congruent to one modulo three,
and all nine columns at every other input. -/
theorem columns_length (n β : Nat) (hβ : β = 1 ∨ β = 4) :
    (columns n β).length = if n % 3 = 1 then 2 else 9 := by
  have h := count_residues β hβ ⟨n % 27, Nat.mod_lt _ (by decide)⟩
  simpa only [columns, Nat.mod_mod_of_dvd n (by decide : 3 ∣ 27)] using h

private theorem subtract_mod (n r v : Nat) (h : (r + v) % 27 = n % 27) :
    (n % 27 + 27 - v % 27) % 27 = r % 27 := by
  rw [Nat.add_mod] at h
  omega

/-- Once the first exponent is at least two, every feasible residual in
this column has the same residue modulo 27, independently of the first coefficient. -/
theorem residual_mod (n α β b d : Nat) (hb : 2 ≤ b)
    (hfit : α * 9 ^ b + β * 25 ^ d ≤ n) :
    (n - (α * 9 ^ b + β * 25 ^ d)) % 27 = residue (n % 27) β d := by
  have h9 : 9 ^ b % 27 = 0 :=
    Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (by decide : 27 ∣ 9 ^ 2) (Nat.pow_dvd_pow 9 hb))
  have hu : (α * 9 ^ b) % 27 = 0 := by
    rw [Nat.mul_mod, h9, Nat.mul_zero, Nat.zero_mod]
  let r := n - (α * 9 ^ b + β * 25 ^ d)
  have he : r + β * 25 ^ d + α * 9 ^ b = n := by
    dsimp only [r]
    omega
  have hr := congrArg (fun x : Nat => x % 27) he
  change (r + β * 25 ^ d + α * 9 ^ b) % 27 = n % 27 at hr
  rw [Nat.add_mod, hu, Nat.add_zero, Nat.mod_mod] at hr
  exact (subtract_mod n r (β * 25 ^ d) hr).symm

/-- Every selected column clears 3 throughout the entire feasible b-window. -/
theorem column_safe {n β d : Nat} (hd : d ∈ columns n β)
    (α b : Nat) (hb : 2 ≤ b) (hfit : α * 9 ^ b + β * 25 ^ d ≤ n) :
    let r := n - (α * 9 ^ b + β * 25 ^ d)
    ¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r) := by
  have h : clears (residue (n % 27) β d) = true := (List.mem_filter.mp hd).2
  rw [← residual_mod n α β b d hb hfit] at h
  have hs := of_decide_eq_true h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27),
    Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] at hs
  simpa only [Nat.dvd_iff_mod_eq_zero] using hs

/-- The fixed-input column contract, with the universal b quantifier inside
the membership condition and no assumption of any simultaneous survivor. -/
theorem uniform_columns (n β : Nat) (hβ : β = 1 ∨ β = 4) :
    ∃ ds : List Nat, ds.Nodup ∧ ds.length = (if n % 3 = 1 then 2 else 9) ∧
      ∀ d ∈ ds, d < 9 ∧ ∀ α b : Nat, 2 ≤ b → α * 9 ^ b + β * 25 ^ d ≤ n →
        let r := n - (α * 9 ^ b + β * 25 ^ d)
        ¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r) := by
  refine ⟨columns n β, columns_nodup n β, columns_length n β hβ, ?_⟩
  intro d hd
  exact ⟨column_lt hd, column_safe hd⟩

end SunThreeColumnsA639
