import ProfileSignature
import ResidualSignatures

namespace PentominoSigned.ResidualSignatures

open DoubleCorner10

abbrev Cell := ℕ × ℕ

def total (S : Finset Cell) : Charge :=
  ⟨weight (stripeDifference false 0) S, weight (stripeDifference false 1) S,
   weight (stripeDifference true 0) S, weight (stripeDifference true 1) S⟩

/-- The stripe score which the holes outside K must supply. -/
def required (n : ℕ) (K : Finset Cell) : Charge :=
  let d := fun axis k => excess n k - excess n 2 - weight (stripeDifference axis k) K
  ⟨d false 0, d false 1, d true 0, d true 1⟩

private theorem point_charge (p : Cell) :
    point (p.1 % 6) (p.2 % 6) =
      ⟨stripeDifference false 0 p, stripeDifference false 1 p,
       stripeDifference true 0 p, stripeDifference true 1 p⟩ := by
  change Charge.mk (stripeDifference false 0 (p.1 % 6, p.2 % 6))
      (stripeDifference false 1 (p.1 % 6, p.2 % 6))
      (stripeDifference true 0 (p.1 % 6, p.2 % 6))
      (stripeDifference true 1 (p.1 % 6, p.2 % 6)) = _
  rw [difference_mod_six false 0 p, difference_mod_six false 1 p,
      difference_mod_six true 0 p, difference_mod_six true 1 p]

theorem total_sites (S : Finset Cell) : sites S.card (total S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sites, total, weight]
  | @insert p S hp ih =>
    rw [Finset.card_insert_of_notMem hp]
    let residue (i : ℕ) : Fin 6 := ⟨i % 6, Nat.mod_lt _ (by decide)⟩
    refine ⟨residue p.1, residue p.2, ?_⟩
    change sites S.card (minus (total (insert p S)) (point (p.1 % 6) (p.2 % 6)))
    rw [point_charge p]
    simpa [total, minus, weight, hp] using ih

/-- A physical packing and any already established subset of its holes give
the exact modulus-six stripe feasibility test at the remaining hole budget. -/
theorem physical_residual {n : ℕ} {F : Finset (Finset Cell)}
    (pack : OMA.S_oeis_a214294.IsPacking n F) {K : Finset Cell}
    (known : K ⊆ packingHoles n F) :
    let h := (packingHoles n F \ K).card
    let s := required n K
    admitted h s.r0 s.r1 ∧ admitted h s.c0 s.c1 := by
  have eq : total (packingHoles n F \ K) = required n K := by
    unfold total required
    rw [residual_difference pack known false 0, residual_difference pack known false 1,
        residual_difference pack known true 0, residual_difference pack known true 1]
  have h := (sites_iff _ _).mp (total_sites (packingHoles n F \ K))
  simpa only [eq] using h

#print axioms PentominoSigned.ResidualSignatures.total_sites
#print axioms PentominoSigned.ResidualSignatures.physical_residual
end PentominoSigned.ResidualSignatures
