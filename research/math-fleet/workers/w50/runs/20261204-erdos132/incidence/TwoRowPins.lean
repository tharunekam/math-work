import ParallelRows
import Mathlib.Tactic.LinearCombination

namespace Erdos132.TwoRowPins

open Erdos132.CollinearRare Erdos132.AngularCount Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Within either weak horizontal half-plane, distance and height determine a point. -/
theorem pinned_count (S : Finset Plane) (p : Plane) (L D : Finset ℝ)
    (level : ∀ x ∈ S, x 1 ∈ L) (length : ∀ x ∈ S, dist x p ∈ D)
    (side : (∀ x ∈ S, p 0 ≤ x 0) ∨ (∀ x ∈ S, x 0 ≤ p 0)) :
    S.card ≤ D.card * L.card := by
  classical
  calc
    S.card ≤ (D ×ˢ L).card := by
      apply card_le_card_of_injOn (fun x : Plane => (dist x p, x 1))
      · intro x hx
        exact mem_product.mpr ⟨length x hx, level x hx⟩
      · intro x hx y hy same
        have len : dist x p = dist y p := congrArg Prod.fst same
        have vert : x 1 = y 1 := congrArg Prod.snd same
        have e := Erdos132.PlanarGram.sqDist_coords x p
        have f := Erdos132.PlanarGram.sqDist_coords y p
        rw [Erdos132.PlanarGram.sqDist, len, vert] at e
        rw [Erdos132.PlanarGram.sqDist] at f
        have sq : (x 0 - p 0)^2 = (y 0 - p 0)^2 := by linarith
        have hor : x 0 = y 0 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
          · linarith
          · rcases side with side | side <;> linarith [side x hx, side y hy]
        ext i
        fin_cases i
        · exact hor
        · exact vert
    _ = _ := card_product _ _

/-- A nonhorizontal translation between two levels can start at only one level. -/
private theorem vertical_product (A : Finset Plane) (a b : ℝ)
    (rows : ∀ x ∈ A, x 1 = a ∨ x 1 = b)
    (p x w : Plane) (hp : p ∈ bases A w) (hx : x ∈ bases A w) :
    w 1 * (x 1 - p 1) = 0 := by
  have root (t : ℝ) (onrow : t = a ∨ t = b) : (t-a)*(t-b)=0 := by
    rcases onrow with rfl|rfl <;> simp
  have equation (y : Plane) (hy : y ∈ bases A w) :
      w 1 * (2*y 1+w 1-a-b) = 0 := by
    obtain ⟨first,last⟩ := mem_filter.mp hy
    have before := root (y 1) (rows y first)
    have after := root ((y+w) 1) (rows (y+w) last)
    change (y 1+w 1-a)*(y 1+w 1-b)=0 at after
    linear_combination after - before
  linear_combination (1/2 : ℝ) * equation x hx - (1/2 : ℝ) * equation p hp

private theorem longer (p x w : Plane) (ne : x ≠ p)
    (horiz : 0 ≤ w 0 * (x 0 - p 0)) (vert : w 1 * (x 1 - p 1) = 0) :
    ‖w‖ < dist (x+w) p := by
  have edge := Erdos132.PlanarGram.sqDist_coords (x+w) p
  have diff := Erdos132.PlanarGram.sqDist_coords x p
  have unit := Erdos132.PlanarGram.sqDist_coords w 0
  have strict := Erdos132.PlanarGram.sqDist_pos ne
  rw [Erdos132.PlanarGram.sqDist] at edge
  rw [Erdos132.PlanarGram.sqDist, dist_zero_right] at unit
  simp only [PiLp.add_apply] at edge
  change ‖w‖ ^ 2 = (w 0 - 0)^2 + (w 1 - 0)^2 at unit
  apply (sq_lt_sq₀ (norm_nonneg _) dist_nonneg).mp
  nlinarith only [edge,diff,unit,strict,horiz,vert]

/-- Choose one endpoint of the longest popular translate so all other translated
endpoints are on one horizontal side and are at distances greater than its length. -/
private theorem endpoint (A : Finset Plane) (a b : ℝ)
    (rows : ∀ x ∈ A, x 1 = a ∨ x 1 = b) (w : Plane) (nonempty : (bases A w).Nonempty) :
    ∃ p ∈ bases A w, (∀ x ∈ (bases A w).erase p, ‖w‖ < dist (x+w) p) ∧
      ((∀ x ∈ bases A w, p 0 ≤ (x+w) 0) ∨ (∀ x ∈ bases A w, (x+w) 0 ≤ p 0)) := by
  classical
  by_cases sign : 0 ≤ w 0
  · obtain ⟨p,hp,least⟩ := (bases A w).exists_min_image (fun x : Plane => x 0) nonempty
    refine ⟨p,hp,?_,Or.inl ?_⟩
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      exact longer p x w ne (mul_nonneg sign (sub_nonneg.mpr (least x mem)))
        (vertical_product A a b rows p x w hp mem)
    · intro x hx
      change p 0 ≤ x 0 + w 0
      linarith [least x hx]
  · obtain ⟨p,hp,greatest⟩ := (bases A w).exists_max_image (fun x : Plane => x 0) nonempty
    refine ⟨p,hp,?_,Or.inr ?_⟩
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      exact longer p x w ne (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge sign)
        (sub_nonpos.mpr (greatest x mem))) (vertical_product A a b rows p x w hp mem)
    · intro x hx
      change x 0 + w 0 ≤ p 0
      linarith [greatest x hx]

/-- For all two-row configurations, each block of six sites forces a further rare distance. -/
theorem popular_bound (A : Finset Plane) (a b : ℝ) (rows : ∀ x ∈ A, x 1 = a ∨ x 1 = b)
    (m : ℕ) (small : m < A.card) (capacity : m * 3 ≤ A.card) :
    m ≤ (rareDistances A).card * 2 := by
  classical
  let L : Finset ℝ := {a,b}
  have level (x : Plane) (hx : x ∈ A) : x 1 ∈ L := by simpa [L] using rows x hx
  have lc : L.card ≤ 2 := by
    have bound := Finset.card_insert_le a ({b} : Finset ℝ)
    simpa [L] using bound
  have ax (d : ℝ) : (axes A d).card ≤ 3 := by
    have h := Erdos132.ParallelRows.axes_le_levels A L level d
    rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with k|k|k <;>
      rw [k] at h <;> omega
  let popular := (vectors A).filter (fun v => m < (bases A v).card)
  have rare_of_small (d : ℝ) (hd : d ∈ A.offDiag.image (fun e => dist e.1 e.2))
      (cap : ∀ v ∈ vectors A, ‖v‖ = d → (bases A v).card ≤ m) : d ∈ rareDistances A := by
    apply mem_filter.mpr
    exact ⟨hd,realized_pos hd,(multiplicity_bound A d m cap).trans
      ((Nat.mul_le_mul_right m (ax d)).trans (by simpa only [Nat.mul_comm] using capacity))⟩
  have count (S : Finset Plane) (p : Plane) (bound : m ≤ S.card) (inside : S ⊆ A)
      (length : ∀ x ∈ S, dist x p ∈ rareDistances A)
      (side : (∀ x ∈ S, p 0 ≤ x 0) ∨ (∀ x ∈ S, x 0 ≤ p 0)) :
      m ≤ (rareDistances A).card * 2 :=
    (bound.trans (pinned_count S p L _ (fun x hx => level x (inside hx)) length side)).trans
      (Nat.mul_le_mul_left _ lc)
  rcases popular.eq_empty_or_nonempty with empty | active
  · obtain ⟨p,hp,least⟩ := A.exists_min_image (fun x : Plane => x 0)
      (card_pos.mp (show 0 < A.card by omega))
    apply count (A.erase p) p (by rw [card_erase_of_mem hp]; omega) (erase_subset _ _) ?_
      (Or.inl fun x hx => least x (mem_erase.mp hx).2)
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    apply rare_of_small _ (mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨mem,hp,ne⟩,rfl⟩)
    intro v hv _
    by_contra! h
    have yes : v ∈ popular := mem_filter.mpr ⟨hv,h⟩
    simp [empty] at yes
  · obtain ⟨w,hw,maximal⟩ := popular.exists_max_image (fun v : Plane => ‖v‖) active
    obtain ⟨_,rich⟩ := mem_filter.mp hw
    obtain ⟨p,hp,longer_than,side⟩ := endpoint A a b rows w (card_pos.mp (by omega))
    let S := ((bases A w).erase p).image (fun x => x+w)
    have num : m ≤ S.card := by
      dsimp [S]
      rw [card_image_of_injective _ (fun _ _ eq => add_right_cancel eq),card_erase_of_mem hp]
      omega
    have inside : S ⊆ A := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (mem_erase.mp hx).2).2
    have half : (∀ x ∈ S, p 0 ≤ x 0) ∨ (∀ x ∈ S, x 0 ≤ p 0) := by
      rcases side with h|h
      · left
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact h x (mem_erase.mp hx).2
      · right
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact h x (mem_erase.mp hx).2
    apply count S p num inside ?_ half
    intro y hy
    have ya := inside hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have larger := longer_than x hx
    have ne := dist_pos.mp ((norm_nonneg w).trans_lt larger)
    apply rare_of_small _ (mem_image.mpr ⟨(x+w,p),mem_offDiag.mpr ⟨ya,(mem_filter.mp hp).1,ne⟩,rfl⟩)
    intro v hv len
    by_contra! h
    have best := maximal v (mem_filter.mpr ⟨hv,h⟩)
    rw [len] at best
    exact (not_lt_of_ge best) larger

theorem linear_bound (A : Finset Plane) (a b : ℝ) (rows : ∀ x ∈ A, x 1 = a ∨ x 1 = b) :
    A.card ≤ 6 * (rareDistances A).card + 2 := by
  by_contra! big
  let m := (rareDistances A).card * 2 + 1
  have cap : m * 3 ≤ A.card := by dsimp [m]; omega
  have sm : m < A.card := by dsimp [m]; omega
  have count := popular_bound A a b rows m sm cap
  dsimp [m] at count
  omega

theorem two_rare_from_nine (A : Finset Plane) (a b : ℝ)
    (rows : ∀ x ∈ A, x 1 = a ∨ x 1 = b) (large : 9 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  have bound := linear_bound A a b rows
  omega

end Erdos132.TwoRowPins

#print axioms Erdos132.TwoRowPins.pinned_count
#print axioms Erdos132.TwoRowPins.popular_bound
#print axioms Erdos132.TwoRowPins.linear_bound
#print axioms Erdos132.TwoRowPins.two_rare_from_nine
