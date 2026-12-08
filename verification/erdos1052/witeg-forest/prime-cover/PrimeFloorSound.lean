module
prelude
public import PrimePoolCover
public import Init.Data.List.MinMax
public import Init.Data.Nat.MinMax
public import Init.Data.Prod
public import Init.Data.BEq
@[expose] public section
namespace WitegPrimePoolCover

theorem checkedSlab {w L Z : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (h : checkedFloors w L Z tags es floors = true)
    {j : Nat} {slab : List Entry} (atJ : (j,slab) ∈ (List.range 6).zip es) :
    checked w (L*2^j) tags slab = true := by
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,allOk⟩ := Bool.and_eq_true_iff.mp first
  exact List.all_eq_true.mp allOk (j,slab) atJ

theorem checkedFloorValues {w L Z : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (h : checkedFloors w L Z tags es floors = true) :
    tags.map (fun q => (q, floorFor L Z q tags (es.flatMap survivors))) = floors := by
  obtain ⟨_,same⟩ := Bool.and_eq_true_iff.mp h
  exact beq_iff_eq.mp same

theorem fold_min_le_initial (xs : List (Nat × Nat)) (initial : Nat) :
    xs.foldl (fun n pd => min n pd.1) initial ≤ initial := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem fold_min_le_hit {p d : Nat} {xs : List (Nat × Nat)} (hit : (p,d) ∈ xs)
    (initial : Nat) : xs.foldl (fun n pd => min n pd.1) initial ≤ p := by
  induction xs generalizing initial with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hit with h | h
    · subst a
      exact Nat.le_trans (fold_min_le_initial xs (min initial p)) (Nat.min_le_right _ _)
    · exact ih h _

theorem floor_le_charged {L Z q p d : Nat} {tags : List Nat} {live : List (Nat × Nat)}
    (mem : (p,d) ∈ live) (hd : 1<d)
    (assigned : ((tags.filter (fun t => d % t == 0)).min?).getD 0 = q)
    (L_low : L ≤ p) (q_low : 2*q-1 ≤ p) : floorFor L Z q tags live ≤ p := by
  apply Nat.max_le.mpr ⟨L_low, Nat.max_le.mpr ⟨q_low,?_⟩⟩
  apply fold_min_le_hit (d:=d)
  exact List.mem_filter.mpr ⟨mem, Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true hd, beq_iff_eq.mpr assigned⟩⟩

theorem floor_le_future {L Z q p : Nat} {tags : List Nat} {live : List (Nat × Nat)}
    (L_low : L ≤ p) (q_low : 2*q-1 ≤ p)
    (large : min (64*L) (2*q*min L Z-1) ≤ p) : floorFor L Z q tags live ≤ p := by
  apply Nat.max_le.mpr ⟨L_low,Nat.max_le.mpr ⟨q_low,?_⟩⟩
  exact Nat.le_trans (fold_min_le_initial _ _) large

end WitegPrimePoolCover
