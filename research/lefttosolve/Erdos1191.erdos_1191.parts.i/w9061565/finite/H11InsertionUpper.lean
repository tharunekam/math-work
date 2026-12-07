import H11Complete
import H11InsertionLower

namespace H11InsertionUpper

open H11Obstruction (mark)
open H11Complete (Original)
open H11RuzsaCore (point)

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private def removedRanks : List ℕ := [10,14,45,74,76,96,126,175,235,427,434,454,526,555,661,667,739,764,796,841,854,855,884,907,986,1119,1146,1183,1194,1241,1288,1341,1351,1365,1422,1460,1508,1526,1551,1581,1648,1678,1735,1736,1836,1858,1866,1891,1910,1946]
def deleted : Finset ℕ := (removedRanks.map mark).toFinset
def Retained : Set ℕ := Original \ (deleted : Set ℕ)

theorem deleted_card : deleted.card = 50 := by decide

private theorem bounded_ranks : removedRanks.all (fun i => decide (i < 2049)) = true := by decide

theorem deleted_subset : (deleted : Set ℕ) ⊆ Original := by
  intro a ha
  have hm : a ∈ removedRanks.map mark := List.mem_toFinset.mp ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact ⟨i,of_decide_eq_true (List.all_eq_true.mp bounded_ranks i hi),rfl⟩

private def oldSearch (x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, lo, hi =>
    let m := (lo+hi)/2
    let y := mark m
    if x=y then true else
      if x<y then oldSearch x n lo m else oldSearch x n (m+1) hi

private def kept (x : ℕ) : Bool := oldSearch x 12 0 2048 && !decide (x ∈ deleted)
private def avoids (lo z : ℕ) : Prop := kept lo = false ∨ kept (lo+z) = false
private instance (lo z : ℕ) : Decidable (avoids lo z) := inferInstanceAs (Decidable (_ ∨ _))

private def safe (z : ℕ) : Prop :=
  avoids (H11CrossData.lowCode z-1) z ∧ avoids (H11ExceptionalDifferences.lower z) z
private instance (z : ℕ) : Decidable (safe z) := inferInstanceAs (Decidable (_ ∧ _))

private def goodRow (k : ℕ) : Prop :=
  let r := mark k
  r ≠ 202 ∧ (r ∈ deleted ∨ (kept r = true ∧ safe (max 202 r - min 202 r) ∧
    (r ≤ 404 → kept (404-r) = false)))
private instance (k : ℕ) : Decidable (goodRow k) := by unfold goodRow; infer_instance

private def block (q : ℕ) : Bool :=
  (List.range 128).all fun j => decide (2049 ≤ 128*q+j ∨ goodRow (128*q+j))

private theorem ok0 : block 0 = true := by decide
private theorem ok1 : block 1 = true := by decide
private theorem ok2 : block 2 = true := by decide
private theorem ok3 : block 3 = true := by decide
private theorem ok4 : block 4 = true := by decide
private theorem ok5 : block 5 = true := by decide
private theorem ok6 : block 6 = true := by decide
private theorem ok7 : block 7 = true := by decide
private theorem ok8 : block 8 = true := by decide
private theorem ok9 : block 9 = true := by decide
private theorem ok10 : block 10 = true := by decide
private theorem ok11 : block 11 = true := by decide
private theorem ok12 : block 12 = true := by decide
private theorem ok13 : block 13 = true := by decide
private theorem ok14 : block 14 = true := by decide
private theorem ok15 : block 15 = true := by decide
private theorem ok16 : block 16 = true := by decide

private theorem all_blocks (q : ℕ) (hq : q < 17) : block q = true := by
  interval_cases q
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16

private theorem each_row (k : ℕ) (hk : k<2049) : goodRow k := by
  have hr := all_blocks (k/128) (by omega)
  have hr' := List.all_eq_true.mp hr (k%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(k/128)+k%128=k := by omega
  change decide (2049 ≤ 128*(k/128)+k%128 ∨ goodRow (128*(k/128)+k%128)) = true at hr'
  rw [he] at hr'
  exact (of_decide_eq_true hr').resolve_left (by omega)

theorem new_outside : 202 ∉ Original := by
  rintro ⟨k,hk,he⟩
  exact (each_row k hk).1 he

private theorem retained_row {r : ℕ} (hr : r ∈ Retained) :
    kept r = true ∧ safe (max 202 r-min 202 r) ∧ (r≤404 → kept (404-r) = false) := by
  obtain ⟨⟨k,hk,rfl⟩,hd⟩ := hr
  exact ((each_row k hk).2).resolve_left hd

private theorem avoids_false {a b z : ℕ} (ha : a ∈ Retained) (hb : b ∈ Retained)
    (h : b=a+z) (hd : avoids a z) : False := by
  rcases hd with h1 | h2
  · rw [(retained_row ha).1] at h1
    contradiction
  · rw [← h, (retained_row hb).1] at h2
    contradiction

private theorem safe_impossible {a b z : ℕ} (ha : a ∈ Retained) (hb : b ∈ Retained)
    (hab : a < b) (h : b = a+z) (hs : safe z) : False := by
  rcases H11Complete.pair_cases ha.1 hb.1 hab with ⟨⟨u,hu⟩,⟨v,hv⟩⟩ | ⟨i,k,hlo,hhi⟩
  · have huv : u ≠ v := by
      rintro rfl
      omega
    have hvu : point v = point u+z := by rw [hu,hv,h]
    have hc := (H11CrossExclusion.core_difference_codes huv hvu).1
    have hl : H11CrossData.lowCode z-1 = a := by rw [hc,hu]; omega
    have hbad := hs.1
    rw [hl] at hbad
    exact avoids_false ha hb h hbad
  · have hne : H11ExceptionalDifferences.exceptional[i.val]! ≠ mark k.val := by
      intro he
      rw [he,min_self] at hlo
      rw [he,max_self] at hhi
      omega
    have hc := (H11ExceptionalDifferences.lower_recovers i.val k.val i.isLt k.isLt).resolve_left hne
    rw [hlo,hhi,show b-a=z by omega] at hc
    have hbad := hs.2
    rw [hc] at hbad
    exact avoids_false ha hb h hbad

private theorem one_new {r a b : ℕ} (hr : r ∈ Retained) (ha : a ∈ Retained)
    (hb : b ∈ Retained) (hs : 202+r = a+b) : False := by
  have hsaf := (retained_row ha).2.1
  rcases lt_trichotomy 202 a with hl | he | hg
  · rw [max_eq_right hl.le,min_eq_left hl.le] at hsaf
    exact safe_impossible hb hr (by omega) (by omega) hsaf
  · exact new_outside (he.symm ▸ ha.1)
  · rw [max_eq_left hg.le,min_eq_right hg.le] at hsaf
    exact safe_impossible hr hb (by omega) (by omega) hsaf

private theorem two_new {a b : ℕ} (ha : a ∈ Retained) (hb : b ∈ Retained)
    (hs : 202+202=a+b) : False := by
  have hh := (retained_row ha).2.2 (by omega)
  have he : 404-a=b := by omega
  rw [he, (retained_row hb).1] at hh
  contradiction

/-- Inserting 202 after removing the specified 50 original marks preserves Sidon. -/
theorem restored : IsSidon (insert 202 Retained) := by
  intro a ha b hb u hu v hv he
  change a=202 ∨ a∈Retained at ha
  change b=202 ∨ b∈Retained at hb
  change u=202 ∨ u∈Retained at hu
  change v=202 ∨ v∈Retained at hv
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
  all_goals first
    | exact H11Complete.original_isSidon _ ha.1 _ hb.1 _ hu.1 _ hv.1 he
    | left; constructor <;> omega
    | right; constructor <;> omega
    | exact (one_new hu hb hv (by omega)).elim
    | exact (one_new hv ha hu (by omega)).elim
    | exact (one_new ha hb hv (by omega)).elim
    | exact (one_new hb ha hu (by omega)).elim
    | exact (two_new hb hv (by omega)).elim
    | exact (two_new ha hu (by omega)).elim

/-- The minimum deletion budget for any fresh insertion below 298 is exactly 50. -/
theorem minimum_deletions :
    IsLeast {n : ℕ | ∃ x < 298, x ∉ Original ∧ ∃ D : Finset ℕ,
      (D : Set ℕ) ⊆ Original ∧ D.card = n ∧ IsSidon (insert x (Original \ (D : Set ℕ)))} 50 := by
  constructor
  · exact ⟨202,by decide,new_outside,deleted,deleted_subset,deleted_card,restored⟩
  · rintro n ⟨x,hx,hfresh,D,_,rfl,hres⟩
    exact H11InsertionLower.lower_bound x hx hfresh D hres

end H11InsertionUpper
