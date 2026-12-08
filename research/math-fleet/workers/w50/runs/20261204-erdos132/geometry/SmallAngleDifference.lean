import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace Erdos132.SmallAngleDifference

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The directed angular differences of a finite set in an additive group. -/
def differences (A : Finset G) : Finset G :=
  (A.product A).image fun p => p.1 - p.2

theorem mem_differences {A : Finset G} {x : G} :
    x ∈ differences A ↔ ∃ a ∈ A, ∃ b ∈ A, x = a - b := by
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ha, b, hb, he.symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩

private def fibers (A : Finset G) (d : G) : Finset G :=
  A.filter fun x => x - d ∈ A

/-- Each directed difference has at least twice the pin count minus the
total difference count many possible upper endpoints. -/
theorem fiber_bound {A : Finset G} {d : G} (hd : d ∈ differences A) :
    2 * A.card ≤ (differences A).card + (fibers A d).card := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_differences.mp hd
  let T (p : G) := A.image fun x => x - p
  have hsize (p : G) : (T p).card = A.card := by
    exact Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hsub (p : G) (hp : p ∈ A) : T p ⊆ differences A := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact mem_differences.mpr ⟨x, hx, p, hp, rfl⟩
  let U := T a ∩ T b
  have hu : (T a ∪ T b).card ≤ (differences A).card :=
    Finset.card_le_card (Finset.union_subset (hsub a ha) (hsub b hb))
  have hi : (U.image fun z => z + a) ⊆ fibers A (a - b) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hza,hzb⟩ := Finset.mem_inter.mp hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hza
    obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hzb
    have ex : z + a = x := by rw [← hxz]; abel
    have ey : z + a - (a - b) = y := by rw [← hyz]; abel
    exact Finset.mem_filter.mpr ⟨ex.symm ▸ hx, ey.symm ▸ hy⟩
  have hs : (U.image fun z => z + a).card = U.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hf := Finset.card_le_card hi
  rw [hs] at hf
  have hsum := Finset.card_union_add_card_inter (T a) (T b)
  change (T a ∪ T b).card + U.card = (T a).card + (T b).card at hsum
  rw [hsize a, hsize b] at hsum
  omega

/-- If directed differences grow by a factor below 3/2, they are closed
under subtraction. This applies to six circular pins with at most seven
directed differences as a subset of the angle group. -/
theorem sub_mem_of_small_difference {A : Finset G}
    (small : 2 * (differences A).card < 3 * A.card)
    {d e : G} (hd : d ∈ differences A) (he : e ∈ differences A) :
    d - e ∈ differences A := by
  have fd := fiber_bound hd
  have fe := fiber_bound he
  have total : A.card < (fibers A d).card + (fibers A e).card := by omega
  obtain ⟨x, hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (show fibers A d ⊆ A from Finset.filter_subset _ _)
    (show fibers A e ⊆ A from Finset.filter_subset _ _) total
  obtain ⟨hdx,hex'⟩ := Finset.mem_inter.mp hx
  exact mem_differences.mpr ⟨x-e, (Finset.mem_filter.mp hex').2,
    x-d, (Finset.mem_filter.mp hdx).2, by abel⟩

theorem six_pins {A : Finset G} (six : A.card = 6)
    (seven : (differences A).card ≤ 7) {d e : G}
    (hd : d ∈ differences A) (he : e ∈ differences A) :
    d - e ∈ differences A :=
  sub_mem_of_small_difference (by omega) hd he

#print axioms six_pins

end Erdos132.SmallAngleDifference
