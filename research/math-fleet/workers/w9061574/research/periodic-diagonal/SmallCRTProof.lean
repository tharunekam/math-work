import SmallCRTGlue
import IndependentPhases

namespace Erdos203Work.PeriodicDiagonal.SmallCRT

private theorem pair_address {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (co : a.Coprime b)
    (i : Fin a) (j : Fin b) :
    ∃! k : Fin (a*b), k.val ≡ i.val [MOD a] ∧ k.val ≡ j.val [MOD b] := by
  let w := Nat.chineseRemainder co i.val j.val
  have hw : w.val < a*b := Nat.chineseRemainder_lt_mul co i.val j.val ha hb
  refine ⟨⟨w.val,hw⟩, w.property, ?_⟩
  intro k hk
  apply Fin.ext
  have e := Nat.chineseRemainder_modEq_unique co hk.1 hk.2
  change k.val % (a*b) = w.val % (a*b) at e
  simpa only [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt hw] using e

/-- The three small CRT cells run through a complete set of residues modulo 720. -/
theorem base_address (x : Fin 16) (y : Fin 9) (z : Fin 5) :
    ∃! k : Fin 720, k.val ≡ x.val [MOD 16] ∧ k.val ≡ y.val [MOD 9] ∧ k.val ≡ z.val [MOD 5] := by
  have c1 : Nat.Coprime 16 9 := by decide
  have c2 : Nat.Coprime (16*9) 5 := by decide
  obtain ⟨i,hi,_⟩ := pair_address (by decide) (by decide) c1 x y
  obtain ⟨k,hk,hu⟩ := pair_address (by decide) (by decide) c2 i z
  refine ⟨k, ⟨(Nat.ModEq.of_dvd (by decide : 16 ∣ 16*9) hk.1).trans hi.1,
    (Nat.ModEq.of_dvd (by decide : 9 ∣ 16*9) hk.1).trans hi.2,hk.2⟩, ?_⟩
  intro j hj
  exact hu j ⟨(Nat.modEq_and_modEq_iff_modEq_mul c1).mp
    ⟨hj.1.trans hi.1.symm,hj.2.1.trans hi.2.symm⟩,hj.2.2⟩

/-- Every accepted product code proves compositeness for the same fixed multiplier. -/
theorem protected_code {k l : ℕ} (x : Point 16) (y : Point 9) (z : Point 5) (t : Fin 253)
    (hx : k ≡ x.1.val [MOD 16] ∧ l ≡ x.2.val [MOD 16])
    (hy : k ≡ y.1.val [MOD 9] ∧ l ≡ y.2.val [MOD 9])
    (hz : k ≡ z.1.val [MOD 5] ∧ l ≡ z.2.val [MOD 5])
    (ht : k+19*l ≡ t.val [MOD 253])
    (hit : common (tag16 x) (tag9 y) (tag5 z) ≠ 0 ∨ extraHit t.val = true) :
    ¬ (2^k*3^l*certResidue+1).Prime := by
  rcases hit with base | extra
  · exact ((product_protected x y z hx hy hz base).transfer
      (by decide : fourthModulus ∣ certModulus) (by decide) (by decide)).nonprime (by positivity)
  · exact (extra_cells ht extra).nonprime (by positivity)

/-- Counts the independently realized horizontal residues of every base point. -/
theorem realized_count :
    (∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5,
      (List.range 253).countP (fun t =>
        (common (tag16 x) (tag9 y) (tag5 z) != 0) || extraHit t)) = 87721920 := by
  have h (m : ℕ) :
      (List.range 253).countP (fun t => (m != 0) || extraHit t) =
        if m = 0 then 33 else 253 := by
    by_cases hm : m = 0 <;> simpa [hm] using (lift_multiplicity (m != 0))
  refine Eq.trans ?_ product_lift_exact
  exact Finset.sum_congr rfl (fun x _ =>
    Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => h _)))

end Erdos203Work.PeriodicDiagonal.SmallCRT
