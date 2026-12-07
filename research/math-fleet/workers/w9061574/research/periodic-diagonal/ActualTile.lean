import SmallCRTProof

namespace Erdos203Work.PeriodicDiagonal.SmallCRT

abbrev Tile := Fin (720*253) × Fin 720
abbrev Code := Point 16 × Point 9 × Point 5 × Fin 253

private def remn (n v : ℕ) (hn : 0 < n) : Fin n :=
  ⟨v%n,Nat.mod_lt v hn⟩

private def point (n k l : ℕ) (hn : 0 < n) : Point n :=
  (remn n k hn,remn n l hn)

private def encode (row : ℕ) (p : Tile) : Code :=
  (point 16 p.1.val p.2.val (by decide),point 9 p.1.val p.2.val (by decide),
   point 5 p.1.val p.2.val (by decide),remn 253 (p.1.val+19*(720*row+p.2.val)) (by decide))

private theorem combine_base {a b : ℕ} (h16 : a ≡ b [MOD 16])
    (h9 : a ≡ b [MOD 9]) (h5 : a ≡ b [MOD 5]) : a ≡ b [MOD 720] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (16*9) 5)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 9)).mp ⟨h16,h9⟩,h5⟩

private theorem injective_encode (row : ℕ) : Function.Injective (encode row) := by
  intro p q h
  have hk := combine_base (show p.1.val ≡ q.1.val [MOD 16] from congrArg (fun z : Code => z.1.1.val) h)
    (show p.1.val ≡ q.1.val [MOD 9] from congrArg (fun z : Code => z.2.1.1.val) h)
    (show p.1.val ≡ q.1.val [MOD 5] from congrArg (fun z : Code => z.2.2.1.1.val) h)
  have hl := combine_base (show p.2.val ≡ q.2.val [MOD 16] from congrArg (fun z : Code => z.1.2.val) h)
    (show p.2.val ≡ q.2.val [MOD 9] from congrArg (fun z : Code => z.2.1.2.val) h)
    (show p.2.val ≡ q.2.val [MOD 5] from congrArg (fun z : Code => z.2.2.1.2.val) h)
  have leq : p.2 = q.2 := Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt p.2.isLt,
    Nat.mod_eq_of_lt q.2.isLt] using hl)
  have ht : p.1.val+19*(720*row+p.2.val) ≡ q.1.val+19*(720*row+q.2.val) [MOD 253] :=
    congrArg (fun z : Code => z.2.2.2.val) h
  have hs : 19*(720*row+p.2.val) ≡ 19*(720*row+q.2.val) [MOD 253] := by rw [leq]
  have hk' := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 720 253)).mp
    ⟨hk,hs.add_right_cancel ht⟩
  exact Prod.ext (Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt p.1.isLt,
    Nat.mod_eq_of_lt q.1.isLt] using hk')) leq

private noncomputable def tileEquiv (row : ℕ) : Tile ≃ Code :=
  Equiv.ofBijective (encode row) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_encode row,by simp [Tile,Code,Point] <;> decide⟩)

private abbrev Good (z : Code) : Prop :=
  common (tag16 z.1) (tag9 z.2.1) (tag5 z.2.2.1) ≠ 0 ∨ extraHit z.2.2.2.val = true

private def marker (z : Code) : ℕ := if Good z then 1 else 0

set_option maxRecDepth 10000 in
private theorem mark_sum (row : ℕ) : (∑ p : Tile, marker (encode row p)) = 87721920 := by
  have tail (m : ℕ) : (∑ t : Fin 253, if m ≠ 0 ∨ extraHit t.val = true then 1 else 0) =
      (if m = 0 then 33 else 253 : ℕ) := by
    by_cases h : m = 0
    · subst m
      decide
    · simp [h]
  calc
    _ = ∑ c : Code, marker c := Fintype.sum_equiv (tileEquiv row) _ _ (fun _ => rfl)
    _ = ∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5, ∑ t : Fin 253, marker (x,y,z,t) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      exact Fintype.sum_prod_type _
    _ = 87721920 := by
      change (∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5, ∑ t : Fin 253,
        if common (tag16 x) (tag9 y) (tag5 z) ≠ 0 ∨ extraHit t.val = true then 1 else 0) = _
      refine Eq.trans ?_ product_lift_exact
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
        Finset.sum_congr rfl (fun z _ => tail _)))

private theorem translated_nonprime (col row : ℕ) (p : Tile) (h : Good (encode row p)) :
    ¬ (2^((720*253)*col+p.1.val)*3^(720*row+p.2.val)*certResidue+1).Prime := by
  have hk : (720*253)*col+p.1.val ≡ p.1.val [MOD 720*253] := Nat.ModEq.modulus_mul_add
  have hl : 720*row+p.2.val ≡ p.2.val [MOD 720] := Nat.ModEq.modulus_mul_add
  have loc (n : ℕ) (hn : 0<n) (d : n ∣ 720) :
      (720*253)*col+p.1.val ≡ (point n p.1.val p.2.val hn).1.val [MOD n] ∧
      720*row+p.2.val ≡ (point n p.1.val p.2.val hn).2.val [MOD n] :=
    ⟨(Nat.ModEq.of_dvd (dvd_trans d (by decide : 720 ∣ 720*253)) hk).trans (Nat.mod_modEq _ _).symm,
     (Nat.ModEq.of_dvd d hl).trans (Nat.mod_modEq _ _).symm⟩
  apply protected_code (point 16 p.1.val p.2.val (by decide)) (point 9 p.1.val p.2.val (by decide))
    (point 5 p.1.val p.2.val (by decide)) (encode row p).2.2.2
  · exact loc 16 (by decide) (by decide)
  · exact loc 9 (by decide) (by decide)
  · exact loc 5 (by decide) (by decide)
  · exact ((Nat.ModEq.of_dvd (by decide : 253 ∣ 720*253) hk).add_right _).trans (Nat.mod_modEq _ _).symm
  · exact h

/-- A lower bound on the number of ordinary nonprime values themselves in every translated tile. -/
theorem actual_nonprime_count (col row : ℕ) :
    87721920 ≤ ∑ p : Tile,
      if (2^((720*253)*col+p.1.val)*3^(720*row+p.2.val)*certResidue+1).Prime then 0 else 1 := by
  rw [← mark_sum row]
  apply Finset.sum_le_sum
  intro p _
  by_cases h : Good (encode row p)
  · simp only [marker, if_pos h, if_neg (translated_nonprime col row p h), le_refl]
  · simp [marker,h]

end Erdos203Work.PeriodicDiagonal.SmallCRT
