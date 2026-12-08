import ProfileSignature
import DoubleCorner10

namespace PentominoSigned.DoubleCorner10

abbrev Cell := ℕ × ℕ

def physicalOffset (n : ℕ) (hi : Bool) (x : ℕ) := if hi then n - 1 - x else x

def physicalCorner (n : ℕ) (hiR hiC : Bool) (p : Fin 4) : List Cell :=
  let lift := fun q : Cell => (physicalOffset n hiR q.1, physicalOffset n hiC q.2)
  [lift (pattern p).1, lift (pattern p).2]

def layout (n : ℕ) (a b c d : Fin 4) (x y : Cell) : List Cell :=
  ((physicalCorner n false false a ++ physicalCorner n false true b) ++
   (physicalCorner n true false c ++ physicalCorner n true true d)) ++ [x,y]

private def score (L : List Cell) : Charge :=
  ⟨(L.map (stripeDifference false 0)).sum, (L.map (stripeDifference false 1)).sum,
   (L.map (stripeDifference true 0)).sum, (L.map (stripeDifference true 1)).sum⟩

private theorem score_append (L M : List Cell) :
    score (L ++ M) = plus (score L) (score M) := by
  simp only [score, List.map_append, List.sum_append, plus]

private theorem score_two (x y : Cell) :
    score [x,y] = plus (point x.1 x.2) (point y.1 y.2) := by
  simp [score, plus, point, component, sign, stripeDifference, rowWeight, colWeight, paritySign]

private theorem point_mod (i j : ℕ) : point (i % 6) (j % 6) = point i j := by
  have i3 : i % 6 % 3 = i % 3 := by omega
  have j3 : j % 6 % 3 = j % 3 := by omega
  have i2 : i % 6 % 2 = i % 2 := by omega
  have j2 : j % 6 % 2 = j % 2 := by omega
  simp only [point, component, sign, i3, j3, i2, j2]

private theorem offset_mod {n x : ℕ} (large : 4 ≤ n) (phaseOne : n % 6 = 1)
    (small : x ≤ 3) (hi : Bool) : physicalOffset n hi x % 6 = offset hi x := by
  cases hi
  · rfl
  · change (n - 1 - x) % 6 = (6 - x % 6) % 6
    omega

private theorem pattern_bounds : ∀ p : Fin 4,
    (pattern p).1.1 ≤ 3 ∧ (pattern p).1.2 ≤ 3 ∧
    (pattern p).2.1 ≤ 3 ∧ (pattern p).2.2 ≤ 3 := by decide

private theorem score_corner {n : ℕ} (large : 4 ≤ n) (phaseOne : n % 6 = 1)
    (hiR hiC : Bool) (p : Fin 4) : score (physicalCorner n hiR hiC p) = corner hiR hiC p := by
  have lift (q : Cell) (r : q.1 ≤ 3) (c : q.2 ≤ 3) :
      point (physicalOffset n hiR q.1) (physicalOffset n hiC q.2) =
        point (offset hiR q.1) (offset hiC q.2) := by
    calc _ = point (physicalOffset n hiR q.1 % 6) (physicalOffset n hiC q.2 % 6) := (point_mod _ _).symm
         _ = _ := by rw [offset_mod large phaseOne r, offset_mod large phaseOne c]
  obtain ⟨a,b,c,d⟩ := pattern_bounds p
  unfold physicalCorner
  rw [score_two]
  exact congrArg₂ plus (lift _ a b) (lift _ c d)

private theorem required_score {n : ℕ} {F : Finset (Finset Cell)} {L : List Cell}
    (pack : OMA.S_oeis_a214294.IsPacking n F) (phaseOne : n % 6 = 1)
    (holes : L.Perm (packingHoles n F).toList) : score L = target := by
  have odd : n % 2 = 1 := by omega
  have tail : n % 3 = 1 := by omega
  have mass (axis : Bool) (k : Fin 3) :
      (L.map (stripeDifference axis k)).sum = if k.val = 0 then 1 else 0 := by
    calc _ = ((packingHoles n F).toList.map (stripeDifference axis k)).sum :=
                (holes.map _).sum_eq
         _ = weight (stripeDifference axis k) (packingHoles n F) :=
                Finset.sum_map_toList _ _
         _ = excess n k - excess n 2 := hole_difference pack axis k
         _ = _ := by
           by_cases hk : k.val = 0
           · simp [excess, tail, odd, hk]
           · have hk' : ¬ k.val < 1 := by omega
             simp [excess, tail, hk, hk']
  change Charge.mk _ _ _ _ = Charge.mk 1 0 1 0
  congr 1
  · exact mass false 0
  · exact mass false 1
  · exact mass true 0
  · exact mass true 1

/-- A physical packing with precisely the four specified double-corner pairs
and two further holes, on a side congruent to 1 modulo 6, forces alternating
types C and D. Each of the two further holes has both coordinates 3 modulo 6. -/
theorem physical_classify {n : ℕ} {F : Finset (Finset Cell)}
    (pack : OMA.S_oeis_a214294.IsPacking n F) (large : 4 ≤ n) (phaseOne : n % 6 = 1)
    (a b c d : Fin 4) (x y : Cell)
    (holes : (layout n a b c d x y).Perm (packingHoles n F).toList) :
    Chiral a b c d ∧ x.1 % 6 = 3 ∧ x.2 % 6 = 3 ∧ y.1 % 6 = 3 ∧ y.2 % 6 = 3 := by
  have total := required_score pack phaseOne holes
  simp only [layout, score_append, score_corner large phaseOne, score_two] at total
  let residue (i : ℕ) : Fin 6 := ⟨i % 6, Nat.mod_lt _ (by decide)⟩
  apply classify a b c d (residue x.1) (residue x.2) (residue y.1) (residue y.2)
  change plus (corners a b c d) (plus (point (x.1 % 6) (x.2 % 6)) (point (y.1 % 6) (y.2 % 6))) = target
  rw [point_mod, point_mod]
  exact total

#print axioms PentominoSigned.DoubleCorner10.physical_classify
end PentominoSigned.DoubleCorner10
