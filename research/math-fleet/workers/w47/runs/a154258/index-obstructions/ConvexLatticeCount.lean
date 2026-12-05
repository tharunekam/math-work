module
prelude
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Div.Lemmas
public import Init.ByCases
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace A154258.ConvexLattice

abbrev Gap := Nat × Nat

def totalLength : List Gap → Nat
  | [] => 0
  | g :: gs => g.1 + g.2 + totalLength gs

private def isShort (T : Nat) (g : Gap) : Bool := decide (g.1 + g.2 ≤ T)

private def longCount (T : Nat) : List Gap → Nat
  | [] => 0
  | g :: gs => if g.1 + g.2 ≤ T then longCount T gs else (longCount T gs).succ

private theorem split_count (T : Nat) (gs : List Gap) :
    (gs.filter (isShort T)).length + longCount T gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.1 + g.2 ≤ T
    · simp [isShort, longCount, h] at *
      omega
    · simp [isShort, longCount, h] at *
      omega

private theorem long_mass (T : Nat) (gs : List Gap) :
    longCount T gs * (T + 1) ≤ totalLength gs := by
  induction gs with
  | nil => simp [longCount, totalLength]
  | cons g gs ih =>
    by_cases h : g.1 + g.2 ≤ T
    · simp only [longCount, if_pos h, totalLength]
      omega
    · simp only [longCount, if_neg h, Nat.succ_mul, totalLength]
      omega

private noncomputable def tiles (m : Nat) (xs : List Nat) : List Gap :=
  xs.flatMap fun x => (List.range m).map fun y => (x,y)

private theorem tiles_length (m : Nat) (xs : List Nat) :
    (tiles m xs).length = xs.length * m := by
  induction xs with
  | nil => simp [tiles]
  | cons x xs ih =>
    change (((List.range m).map fun y => (x,y)) ++ tiles m xs).length = xs.length.succ * m
    rw [List.length_append, List.length_map, List.length_range, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem short_count (T : Nat) (gs : List Gap) (distinct : gs.Nodup) :
    (gs.filter (isShort T)).length ≤ (T+1)^2 := by
  have subset : gs.filter (isShort T) ⊆ tiles (T+1) (List.range (T+1)) := by
    intro g hg
    have h : g.1 + g.2 ≤ T := of_decide_eq_true (List.mem_filter.mp hg).2
    apply List.mem_flatMap.mpr
    refine ⟨g.1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    exact ⟨g.2, List.mem_range.mpr (by omega), rfl⟩
  have nodup : (gs.filter (isShort T)).Nodup := List.Pairwise.filter _ distinct
  have bound := nodup.length_le_of_subset subset
  simpa only [tiles_length, List.length_range, Nat.pow_two] using bound

/-- On a coordinate-monotone lattice arc with distinct successive gap vectors,
    the length budget bounds all long gaps and a square grid bounds the short ones. -/
theorem gap_count (T L : Nat) (gs : List Gap) (distinct : gs.Nodup)
    (budget : totalLength gs ≤ 2*L) :
    gs.length ≤ (T+1)^2 + (2*L)/(T+1) := by
  have short := short_count T gs distinct
  have long := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ T)).mpr
    (Nat.le_trans (long_mass T gs) budget)
  rw [← split_count T gs]
  exact Nat.add_le_add short long

/-- A graph in a square of side L may take a cut at the ceiling cube root of L.
    This integer form gives the two-thirds lattice-point exponent. -/
theorem cubic_gap_count (T L : Nat) (gs : List Gap) (distinct : gs.Nodup)
    (budget : totalLength gs ≤ 2*L) (cube : L ≤ (T+1)^3) :
    gs.length ≤ 3*(T+1)^2 := by
  have scale : 2*L ≤ (2*(T+1)^2)*(T+1) := by
    calc
      2*L ≤ 2*(T+1)^3 := Nat.mul_le_mul_left 2 cube
      _ = (2*(T+1)^2)*(T+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have quotient : (2*L)/(T+1) ≤ 2*(T+1)^2 := by
    apply (Nat.div_le_iff_le_mul (Nat.zero_lt_succ T)).mpr
    have aligned : 2*L ≤ (2*(T+1)^2)*T.succ := scale
    omega
  have bound := gap_count T L gs distinct budget
  omega

#print axioms gap_count
#print axioms cubic_gap_count
end A154258.ConvexLattice
