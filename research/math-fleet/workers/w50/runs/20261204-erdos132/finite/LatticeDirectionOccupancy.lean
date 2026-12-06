import LatticeDirectionCardinality
import LatticeDirectionFold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos132.LatticeDirections

open Finset
open scoped Classical

/-- Sites whose intercept at this signed slope is the specified rational number. -/
noncomputable def occupants {α : Type*} (A : Finset α) (site : α → ℤ × ℤ)
    (k : Option ℚ) (b : ℚ) : Finset α := A.filter (fun x => intercept k (site x)=b)

@[simp] theorem mem_occupants {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    {k : Option ℚ} {b : ℚ} {x : α} :
    x∈occupants A site k b ↔ x∈A ∧ intercept k (site x)=b := mem_filter

private theorem member {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    {p x : α} (hp : p∈A) (hx : x∈A) (ne : p≠x) :
    slope (site p-site x)∈dirs A site :=
  mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨hp,hx,ne⟩,rfl⟩

/-- If each line through p has at most L sites, each signed slope from p
accounts for at most L−1 of the other sites. -/
theorem bounded_lines_through_site {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    {p : α} (hp : p∈A) {L : ℕ}
    (cap : ∀ k∈dirs A site, (occupants A site k (intercept k (site p))).card≤L) :
    A.card-1≤(dirs A site).card*(L-1) := by
  classical
  let f (x : α) := slope (site p-site x)
  have maps (x : α) (hx : x∈A.erase p) : f x∈dirs A site :=
    member hp (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  have cells (k : Option ℚ) (hk : k∈dirs A site) :
      ((A.erase p).filter (fun x => f x=k)).card≤L-1 := by
    let line := occupants A site k (intercept k (site p))
    have pin : p∈line := mem_occupants.mpr ⟨hp,rfl⟩
    have subset : (A.erase p).filter (fun x => f x=k) ⊆ line.erase p := by
      intro x hx
      have he := mem_filter.mp hx
      have pair := mem_erase.mp he.1
      have geom := (intercept_slope (site p) (site x)).symm
      change intercept (f x) (site x)=intercept (f x) (site p) at geom
      rw [he.2] at geom
      exact mem_erase.mpr ⟨pair.1,mem_occupants.mpr ⟨pair.2,geom⟩⟩
    calc
      _ ≤ (line.erase p).card := card_le_card subset
      _ = line.card-1 := card_erase_of_mem pin
      _ ≤ _ := Nat.sub_le_sub_right (cap k hk) 1
  calc
    A.card-1 = (A.erase p).card := (card_erase_of_mem hp).symm
    _ = ∑ k ∈ dirs A site, ((A.erase p).filter (fun x => f x=k)).card :=
      card_eq_sum_card_fiberwise (by intro x hx; exact maps x hx)
    _ ≤ ∑ _k ∈ dirs A site, (L-1) := sum_le_sum cells
    _ = _ := by simp

theorem bounded_lines_folded {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    {p : α} (hp : p∈A) {L : ℕ}
    (cap : ∀ k∈dirs A site, (occupants A site k (intercept k (site p))).card≤L) :
    A.card-1≤(2*(folded A site).card)*(L-1) :=
  (bounded_lines_through_site hp cap).trans (Nat.mul_le_mul_right _ (dirs_le_twice_folded A site))

theorem no_three_at_site {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    {p : α} (hp : p∈A)
    (cap : ∀ k∈dirs A site, (occupants A site k (intercept k (site p))).card≤2) :
    A.card-1≤2*(folded A site).card := by
  simpa using bounded_lines_folded hp cap

/-- From an off-line site, the occupants of a line of size at least two give
distinct slopes, all different from the slope of the occupied line itself. -/
theorem occupied_line_lt_dirs {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    (injective : Set.InjOn site (A : Set α)) {p : α} (hp : p∈A)
    {k : Option ℚ} {b : ℚ} (outside : intercept k (site p)≠b)
    (two : 1<(occupants A site k b).card) :
    (occupants A site k b).card<(dirs A site).card := by
  classical
  let T := occupants A site k b
  let f (x : α) := slope (site p-site x)
  have data (x : α) (hx : x∈T) : x∈A ∧ intercept k (site x)=b := mem_occupants.mp hx
  have inc (x : α) : intercept (f x) (site p)=intercept (f x) (site x) :=
    intercept_slope _ _
  have avoids (x : α) (hx : x∈T) : f x≠k := by
    intro eq
    have h := inc x
    rw [eq] at h
    exact outside (h.trans (data x hx).2)
  have visible : Set.InjOn f (T : Set α) := by
    intro x hx y hy same
    by_contra ne
    have diff : site x≠site y := fun h => ne (injective (data x hx).1 (data y hy).1 h)
    have align : intercept (f x) (site x)=intercept (f x) (site y) := by
      calc
        _ = intercept (f x) (site p) := (inc x).symm
        _ = _ := by rw [same]; exact inc y
    have ray := eq_slope_of_intercept diff align
    have base := eq_slope_of_intercept diff ((data x hx).2.trans (data y hy).2.symm)
    exact avoids x hx (ray.trans base.symm)
  have hit : k∈dirs A site := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    have diff : site x≠site y := fun h => ne (injective (data x hx).1 (data y hy).1 h)
    have eq := eq_slope_of_intercept diff ((data x hx).2.trans (data y hy).2.symm)
    rw [eq]
    exact member (data x hx).1 (data y hy).1 ne
  have subset : T.image f ⊆ (dirs A site).erase k := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    have ne : p≠x := fun eq => outside ((congrArg (fun z => intercept k (site z)) eq).trans (data x hx).2)
    exact mem_erase.mpr ⟨avoids x hx,member hp (data x hx).1 ne⟩
  have card := card_le_card subset
  rw [card_image_of_injOn visible,card_erase_of_mem hit] at card
  have pos := card_pos.mpr ⟨k,hit⟩
  change T.card < _
  omega

theorem occupied_line_lt_twice_folded {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    (injective : Set.InjOn site (A : Set α)) {p : α} (hp : p∈A)
    {k : Option ℚ} {b : ℚ} (outside : intercept k (site p)≠b)
    (two : 1<(occupants A site k b).card) :
    (occupants A site k b).card<2*(folded A site).card :=
  lt_of_lt_of_le (occupied_line_lt_dirs injective hp outside two) (dirs_le_twice_folded A site)

end Erdos132.LatticeDirections

#print axioms Erdos132.LatticeDirections.bounded_lines_through_site
#print axioms Erdos132.LatticeDirections.bounded_lines_folded
#print axioms Erdos132.LatticeDirections.no_three_at_site
#print axioms Erdos132.LatticeDirections.occupied_line_lt_dirs
#print axioms Erdos132.LatticeDirections.occupied_line_lt_twice_folded
