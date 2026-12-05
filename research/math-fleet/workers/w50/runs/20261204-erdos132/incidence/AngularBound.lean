import AngularCount

namespace Erdos132.AngularBound

open Erdos132.CollinearRare Erdos132.AngularCount Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical InnerProductSpace

private theorem forward_from_extreme (A : Finset Plane) (p x : Plane) (hx : x ∈ A)
    (maximal : ∀ y ∈ A, ‖y‖ ≤ ‖p‖) (ne : x ≠ p) : 0 < ⟪-p,x-p⟫_ℝ := by
  have sq := norm_add_sq_real p (x-p)
  have cancel : p+(x-p)=x := by abel
  rw [cancel] at sq
  have small := sq_le_sq' (show -‖p‖ ≤ ‖x‖ by linarith only [norm_nonneg p,norm_nonneg x]) (maximal x hx)
  have positive := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [inner_neg_left]
  linarith only [sq,small,positive]

private theorem growth (p x w : Plane) (ne : x ≠ p) (least : ⟪w,p⟫_ℝ ≤ ⟪w,x⟫_ℝ)
    (nonzero : w ≠ 0) : ‖w‖ < dist (x+w) p ∧ 0 < ⟪w,x+w-p⟫_ℝ := by
  have gap : 0 ≤ ⟪w,x-p⟫_ℝ := by rw [inner_sub_right]; linarith
  have strict := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have sq := norm_add_sq_real w (x-p)
  have rearrange : x+w-p=w+(x-p) := by abel
  constructor
  · rw [dist_eq_norm,rearrange]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [gap,strict,sq]
  · rw [rearrange,inner_add_right]
    exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr nonzero) gap

/-- There is a pin and a common open half-plane containing at least m
selected endpoints. Every displacement of any of their radii occurs as
an oriented translation at most m times in the entire configuration. -/
theorem translation_witness (A : Finset Plane) (m : ℕ) (size : m < A.card) :
    ∃ p ∈ A, ∃ w : Plane, ∃ S : Finset Plane, m ≤ S.card ∧ S ⊆ A ∧
      (∀ x ∈ S, 0 < ⟪w,x-p⟫_ℝ) ∧
      (∀ x ∈ S, ∀ v ∈ vectors A, ‖v‖=dist x p → (bases A v).card ≤ m) := by
  classical
  let popular := (vectors A).filter (fun v => m < (bases A v).card)
  rcases popular.eq_empty_or_nonempty with empty | active
  · obtain ⟨p,hp,maximum⟩ := A.exists_max_image (fun x : Plane => ‖x‖)
      (card_pos.mp (show 0 < A.card by omega))
    refine ⟨p,hp,-p,A.erase p,?_,erase_subset _ _,?_,?_⟩
    · rw [card_erase_of_mem hp]
      omega
    · intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      exact forward_from_extreme A p x hx maximum ne
    · intro _ _ v hv _
      by_contra! h
      have yes : v ∈ popular := mem_filter.mpr ⟨hv,h⟩
      simpa [empty] using yes
  · obtain ⟨w,hw,longest⟩ := popular.exists_max_image (fun v : Plane => ‖v‖) active
    obtain ⟨hwv,rich⟩ := mem_filter.mp hw
    obtain ⟨e,he,ew⟩ := mem_image.mp hwv
    have nz : w ≠ 0 := by
      rw [←ew]
      exact sub_ne_zero.mpr (mem_offDiag.mp he).2.2
    obtain ⟨p,hp,minimum⟩ := (bases A w).exists_min_image (fun x => ⟪w,x⟫_ℝ)
      (card_pos.mp (show 0 < (bases A w).card by omega))
    let S := ((bases A w).erase p).image (fun x => x+w)
    have n : m ≤ S.card := by
      change m ≤ (((bases A w).erase p).image (fun x => x+w)).card
      rw [card_image_of_injective _ (fun _ _ eq => add_right_cancel eq),card_erase_of_mem hp]
      omega
    have info {y : Plane} (hy : y ∈ S) : y ∈ A ∧ ‖w‖ < dist y p ∧ 0 < ⟪w,y-p⟫_ℝ := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      exact ⟨(mem_filter.mp hx).2,growth p x w ne (minimum _ hx) nz⟩
    refine ⟨p,(mem_filter.mp hp).1,w,S,n,fun _ h => (info h).1,fun _ h => (info h).2.2,?_⟩
    intro y hy v hv eq
    by_contra! h
    have on := longest v (mem_filter.mpr ⟨hv,h⟩)
    rw [eq] at on
    exact (not_lt_of_ge on) (info hy).2.1

/-- Given at most B unoriented axes per individual length, selecting a
longest displacement with more than m translates produces m rare pin
endpoints whenever m*B≤n. -/
theorem rare_of_bounded_directions (A : Finset Plane) (m B : ℕ) (size : m < A.card)
    (capacity : m*B ≤ A.card) (directions : ∀ d : ℝ, (axes A d).card ≤ B) :
    m ≤ (rareDistances A).card*B := by
  classical
  obtain ⟨p,hp,w,S,n,inside,forward,small⟩ := translation_witness A m size
  apply n.trans (pin_bound A S p w B hp inside forward ?_ directions)
  intro x hx
  have ne : x ≠ p := by
    intro eq
    simpa [eq] using forward x hx
  have hd : dist x p ∈ A.offDiag.image (fun e => dist e.1 e.2) :=
    mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨inside hx,hp,ne⟩,rfl⟩
  apply mem_filter.mpr
  refine ⟨hd,realized_pos hd,(multiplicity_bound A _ m (small x hx)).trans ?_⟩
  exact (Nat.mul_le_mul_right m (directions _)).trans (by simpa only [Nat.mul_comm] using capacity)

/-- A division-free form makes the growth consequence immediate. -/
theorem card_le_angular (A : Finset Plane) (B : ℕ) (pos : 0 < B)
    (directions : ∀ d : ℝ, (axes A d).card ≤ B) :
    A.card ≤ ((rareDistances A).card*B+1)*B := by
  by_contra! h
  let k := (rareDistances A).card*B+1
  have product : k*B < A.card := h
  have bound := rare_of_bounded_directions A k B
    ((Nat.le_mul_of_pos_right k pos).trans_lt product) product.le directions
  change (rareDistances A).card*B+1 ≤ (rareDistances A).card*B at bound
  omega

end Erdos132.AngularBound

#print axioms Erdos132.AngularBound.rare_of_bounded_directions
#print axioms Erdos132.AngularBound.card_le_angular
