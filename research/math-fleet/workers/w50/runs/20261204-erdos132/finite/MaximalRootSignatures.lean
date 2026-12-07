import CollinearRare
import PlanarGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Erdos132.MaximalRootSignatures

open Finset Erdos132.PlanarGram
open scoped Classical

/-- A set supporting identical distance signatures for a pair of distinct points lies on a line. -/
theorem collinear_of_same_signature (B : Finset Plane) {x y : Plane} (xy : x ≠ y)
    (agree : ∀ p ∈ B, dist x p = dist y p) : Collinear ℝ (B : Set Plane) := by
  classical
  obtain empty | ⟨o,ho⟩ := B.eq_empty_or_nonempty
  · simpa only [empty,Finset.coe_empty] using collinear_empty ℝ Plane
  have orth (p : Plane) (hp : p ∈ B) :
      (x 0-y 0)*(p 0-o 0)+(x 1-y 1)*(p 1-o 1)=0 := by
    have a : sqDist x p = sqDist y p := congrArg (fun t : ℝ => t^2) (agree p hp)
    have b : sqDist x o = sqDist y o := congrArg (fun t : ℝ => t^2) (agree o ho)
    simp only [sqDist_coords] at a b
    linear_combination (b-a)/2
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  by_cases h : x 1-y 1=0
  · have ne : x 0-y 0 ≠ 0 := by
      intro z
      apply xy
      ext i
      fin_cases i
      · exact sub_eq_zero.mp z
      · exact sub_eq_zero.mp h
    refine ⟨o, (!₂[0,1] : Plane), ?_⟩
    intro p hp
    refine ⟨p 1-o 1, ?_⟩
    have a := orth p hp
    rw [h,zero_mul,add_zero] at a
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left ne)
    ext i
    fin_cases i
    · change p 0=(p 1-o 1)*0+o 0
      simpa using eq
    · change p 1=(p 1-o 1)*1+o 1
      ring
  · refine ⟨o, (!₂[1,-(x 0-y 0)/(x 1-y 1)] : Plane), ?_⟩
    intro p hp
    refine ⟨p 0-o 0, ?_⟩
    ext i
    fin_cases i
    · change p 0=(p 0-o 0)*1+o 0
      ring
    · change p 1=(p 0-o 0)*(-(x 0-y 0)/(x 1-y 1))+o 1
      field_simp [h]
      linear_combination orth p hp

/-- At most k+1 anchor points can agree on two signatures if all anchor-to-anchor
lengths belong to a k-element palette. -/
theorem agreement_bound (B : Finset Plane) (palette : Finset ℝ)
    (inside : ∀ p ∈ B, ∀ q ∈ B, p≠q → dist p q ∈ palette)
    {x y : Plane} (xy : x ≠ y) (agree : ∀ p ∈ B, dist x p=dist y p) :
    B.card ≤ palette.card+1 := by
  classical
  have col := collinear_of_same_signature B xy agree
  have bound := CollinearRare.pred_card_le_rare B col
  have sub : OMA.S_erdos_132.rareDistances B ⊆ palette := by
    intro d hd
    obtain ⟨⟨p,q⟩,inB,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp inB
    exact inside p hp q hq ne
  have total : B.card-1≤palette.card := bound.trans (card_le_card sub)
  omega

/-- In particular, six four-distance anchors distinguish every point of the plane. -/
theorem distinguish (B : Finset Plane) (palette : Finset ℝ)
    (inside : ∀ p ∈ B, ∀ q ∈ B, p≠q → dist p q ∈ palette)
    (size : palette.card+1 < B.card) :
    Function.Injective (fun x : Plane => fun p : B => dist x (p : Plane)) := by
  intro x y eq
  by_contra ne
  exact (not_le_of_gt size) (agreement_bound B palette inside ne
    (fun p hp => congrFun eq ⟨p,hp⟩))

/-- Extend a diameter-free seed inside A so every omitted point sees the
diameter at least once among the resulting anchors. -/
theorem maximal_root (A seed : Finset Plane) (D : ℝ) (pos : 0<D)
    (included : seed⊆A) (free : ∀ p ∈ seed, ∀ q ∈ seed, dist p q ≠ D) :
    ∃ B ⊆ A, seed ⊆ B ∧ (∀ p ∈ B, ∀ q ∈ B, dist p q ≠ D) ∧
      ∀ p ∈ A, p ∉ B → ∃ q ∈ B, dist p q=D := by
  classical
  let candidates := A.powerset.filter (fun S => seed ⊆ S ∧ ∀ p ∈ S, ∀ q ∈ S, dist p q ≠ D)
  have init : seed ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr included,Subset.rfl,free⟩
  obtain ⟨B,hB,largest⟩ := candidates.exists_max_image Finset.card ⟨seed,init⟩
  obtain ⟨sub,contain,safe⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp sub,contain,safe,?_⟩
  intro p hp outside
  by_contra! miss
  have addSafe : ∀ x ∈ insert p B, ∀ y ∈ insert p B, dist x y ≠ D := by
    intro x hx y hy
    rcases mem_insert.mp hx with xp|xb
    · rcases mem_insert.mp hy with yp|yb
      · simpa only [xp,yp,dist_self] using pos.ne
      · simpa only [xp] using miss y yb
    · rcases mem_insert.mp hy with yp|yb
      · simpa only [yp,dist_comm x p] using miss x xb
      · exact safe x xb y yb
  have larger : insert p B ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hp (mem_powerset.mp sub)),contain.trans (subset_insert _ _),addSafe⟩
  have bad := largest _ larger
  rw [card_insert_of_notMem outside] at bad
  omega

end Erdos132.MaximalRootSignatures
#print axioms Erdos132.MaximalRootSignatures.collinear_of_same_signature
#print axioms Erdos132.MaximalRootSignatures.agreement_bound
#print axioms Erdos132.MaximalRootSignatures.distinguish
#print axioms Erdos132.MaximalRootSignatures.maximal_root
