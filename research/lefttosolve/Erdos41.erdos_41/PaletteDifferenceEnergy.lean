module
prelude
public import PalettePairFaces
public import PaletteGridNorm
public import Init.Data.List.Perm
public import Init.Data.AC

@[expose] public section
namespace Erdos41.PaletteDifferenceEnergy
open PaletteProductTest PaletteCollisionBins PalettePairFaces PaletteGridNorm

private theorem moment_perm {x y : List Nat} (p : x.Perm y) : moment x = moment y := by
  induction p with
  | nil => rfl
  | cons a h ih => simp [moment,ih]
  | swap a b xs => simp [moment,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem finish (m F S V E w : Nat) (low : m*m*F ≤ S*w)
    (high : w*w ≤ E*(V*F)) : (m*m)*(m*m)*F ≤ S*S*V*E := by
  rcases Decidable.em (F=0) with zero|nz
  · simp [zero]
  · apply Nat.le_of_mul_le_mul_right (c:=F) _ (Nat.pos_of_ne_zero nz)
    calc
      (m*m*(m*m)*F)*F = (m*m*F)*(m*m*F) := by ac_rfl
      _ ≤ (S*w)*(S*w) := Nat.mul_le_mul low low
      _ = S*S*(w*w) := by ac_rfl
      _ ≤ S*S*(E*(V*F)) := Nat.mul_le_mul_left (S*S) high
      _ = (S*S*V*E)*F := by ac_rfl

/-- Integer form of the full tensor lower bound. The residue table may be
listed in any CRT order. The key may be any label realizing the same local
zero/nonzero test on each actual ordered pair. -/
theorem energy (ps : List (Palette α)) (xs : List α) (Q : Nat)
    (key : α×α → Nat) (g : Nat → Nat)
    (inside : ∀z∈allPairs xs,key z<Q)
    (compatible : ∀z∈allPairs xs,weight (ps.map Palette.axis) z=g (key z))
    (cells : ((List.range Q).map g).Perm (table (ps.map Palette.axis))) :
    xs.length^4*factors (ps.map Palette.axis) ≤
      (supports (ps.map Palette.axis))^2*nonzeroBins (ps.map Palette.axis)*
        ((List.range Q).map (fun j => (occupancy key (allPairs xs) j)^2)).sum := by
  let cs := ps.map Palette.axis
  let events := allPairs xs
  let hist := occupancy key events
  let w := ((List.range Q).map (fun j => hist j*g j)).sum
  let E := ((List.range Q).map (fun j => (hist j)^2)).sum
  have lw := pair_test ps xs
  rw [score_eq_sum] at lw
  have eqs : (events.map (weight cs)).sum = w := by
    calc
      (events.map (weight cs)).sum = (events.map (fun z => g (key z))).sum :=
        congrArg List.sum (List.map_congr_left compatible)
      _ = w := (grouped key events Q g inside).symm
  have low : xs.length*xs.length*factors cs ≤ supports cs*w := by
    change xs.length^2*factors cs ≤ supports cs*(events.map (weight cs)).sum at lw
    simpa only [Nat.pow_two,eqs] using lw
  have squares : ((List.range Q).map (fun j => (g j)^2)).sum = nonzeroBins cs*factors cs := by
    rw [←moment_map]
    exact (moment_perm cells).trans (table_norm cs)
  have high := nat_cauchy (List.range Q) hist g
  rw [squares] at high
  change w^2 ≤ E*(nonzeroBins cs*factors cs) at high
  change xs.length^4*factors cs ≤ (supports cs)^2*nonzeroBins cs*E
  have final := finish xs.length (factors cs) (supports cs) (nonzeroBins cs) E w
    low (by simpa only [Nat.pow_two] using high)
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using final

end Erdos41.PaletteDifferenceEnergy
#print axioms Erdos41.PaletteDifferenceEnergy.energy
