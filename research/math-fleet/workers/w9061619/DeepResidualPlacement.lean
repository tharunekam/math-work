import ResidualPlacement

/-! # Realizing stripe signatures outside arbitrary corner boxes -/

namespace PentominoSigned.ResidualPlacement

open DoubleCorner10 ResidualSignatures

/-- A point in the middle horizontal strip avoids all four width-d corner boxes. -/
def insideMiddle (n d : Nat) (p : Cell) : Prop :=
  d ≤ p.1 ∧ p.1 + d < n ∧ p.2 < n

private def shiftedRow (d : Nat) (r : Fin 6) : Nat :=
  d + (r.val + 6 - d % 6) % 6

private theorem shifted_mod (d : Nat) (r : Fin 6) : shiftedRow d r % 6 = r.val := by
  have hr := r.isLt
  unfold shiftedRow
  omega

/-- Any h residue pairs have distinct representatives in the six consecutive
rows beginning at d, provided there is room for h horizontal periods. -/
theorem middle_representatives {n d h : Nat} (rows : 2 * d + 6 ≤ n)
    (cols : 6 * h ≤ n) (f : Fin h → Residue) :
    ∃ p : Fin h → Cell, Function.Injective p ∧ ∀ i,
      insideMiddle n d (p i) ∧ (p i).1 % 6 = (f i).1.val ∧
        (p i).2 % 6 = (f i).2.val := by
  let p (i : Fin h) : Cell := (shiftedRow d (f i).1, 6 * i.val + (f i).2.val)
  refine ⟨p, ?_, ?_⟩
  · intro i j same
    have hc := congrArg Prod.snd same
    change 6 * i.val + (f i).2.val = 6 * j.val + (f j).2.val at hc
    have hi := (f i).2.isLt
    have hj := (f j).2.isLt
    apply Fin.ext
    omega
  · intro i
    refine ⟨?_, shifted_mod d (f i).1, ?_⟩
    · have hi := i.isLt
      have hc := (f i).2.isLt
      change d ≤ shiftedRow d (f i).1 ∧ shiftedRow d (f i).1 + d < n ∧
        6 * i.val + (f i).2.val < n
      unfold shiftedRow
      omega
    · have hc := (f i).2.isLt
      change (6 * i.val + (f i).2.val) % 6 = (f i).2.val
      omega

/-- In particular, a stripe-feasible word of at most four additional holes on
a board of side at least 36 can avoid all four complete depth-15 corner boxes. -/
theorem outside_depth_fifteen {n h : Nat} (hn : 36 ≤ n) (hh : h ≤ 4) (s : Charge)
    (fits : admitted h s.r0 s.r1 ∧ admitted h s.c0 s.c1) :
    ∃ (L : List Residue) (p : Fin L.length → Cell), L.length = h ∧ accounts L s ∧
      Function.Injective p ∧ ∀ i, insideMiddle n 15 (p i) ∧
        (p i).1 % 6 = (L.get i).1.val ∧ (p i).2 % 6 = (L.get i).2.val := by
  obtain ⟨L, _, size, score, _⟩ := (stripe_placement_iff (n := 17) (by decide) hh s).mp fits
  obtain ⟨p, inj, placed⟩ := middle_representatives (d := 15) (n := n)
    (by omega) (by omega : 6 * L.length ≤ n) L.get
  exact ⟨L, p, size, score, inj, placed⟩

#print axioms PentominoSigned.ResidualPlacement.middle_representatives
#print axioms PentominoSigned.ResidualPlacement.outside_depth_fifteen
end PentominoSigned.ResidualPlacement
