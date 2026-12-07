import PencilShallowExposure
import ActualLightIncidence

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Erdos132.RobustPencilIncidence (edges light_actual local_rank_rows)

private noncomputable def upperIndex (A : Finset Plane) (d : ℝ) : ℕ :=
  ((lengths A).filter (d<·)).card

private theorem index_drop {A : Finset Plane} {d e : ℝ} (de : d<e) (eA : e∈lengths A) :
    upperIndex A e<upperIndex A d := by
  classical
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,lt_trans de (mem_filter.mp ht).2⟩
  · intro eq
    have m : e∈(lengths A).filter (d<·) := mem_filter.mpr ⟨eA,de⟩
    rw [←eq] at m
    exact (lt_irrefl e) (mem_filter.mp m).2

private theorem top_positive {A : Finset Plane} {K : ℕ} {d : ℝ} (rank : d∈top K (lengths A)) :
    0<d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_top.mp rank).1
  exact dist_pos.mpr (mem_offDiag.mp hp).2.2

/-- Sum the actual numerical ranks before applying the canonical ordered
multiplicity bound. This gives the sharp leading 4K² factor rather than 8K². -/
theorem all_upper_rows (A S : Finset Plane) (sub : S⊆A) (K : ℕ) :
    (∑d∈top K (lengths A),(edges S d).card) ≤ (4*K^2)*S.card := by
  classical
  let T := top K (lengths A)
  have rowBound (d : ℝ) (hd : d∈T) : (edges S d).card≤2*(4*upperIndex A d+1)*S.card := by
    apply OMA.R_erdos_132_R2.offDiag_dist_card_le_of_upper_rank S.card S d (upperIndex A d)
      rfl (top_positive hd)
    apply card_le_card
    intro r hr
    obtain ⟨present,big⟩ := mem_filter.mp hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp present
    obtain ⟨a,b,n⟩ := mem_offDiag.mp hp
    exact mem_filter.mpr ⟨length_mem (sub a) (sub b) n,big⟩
  have indexInj : Set.InjOn (upperIndex A) (↑T : Set ℝ) := by
    intro d hd e he eq
    rcases lt_trichotomy d e with lt|same|gt
    · exact False.elim ((index_drop lt (mem_top.mp he).1).ne eq.symm)
    · exact same
    · exact False.elim ((index_drop gt (mem_top.mp hd).1).ne eq)
  have inc : T.image (upperIndex A)⊆range K := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_top.mp hd).2
  have series (k : ℕ) : (∑i∈range k,2*(4*i+1))≤4*k^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith only [ih]
  have upper : (∑d∈T,2*(4*upperIndex A d+1))≤4*K^2 := by
    calc
      _ = ∑i∈T.image (upperIndex A),2*(4*i+1) := (Finset.sum_image indexInj).symm
      _ ≤ ∑i∈range K,2*(4*i+1) := Finset.sum_le_sum_of_subset_of_nonneg inc (by intros; omega)
      _ ≤ _ := series K
  calc
    _ ≤ ∑d∈T,2*(4*upperIndex A d+1)*S.card := sum_le_sum rowBound
    _ = (∑d∈T,2*(4*upperIndex A d+1))*S.card := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ upper

private theorem below_top {A : Finset Plane} {x w : Plane} {K : ℕ} {r : ℝ} (xA : x∈A) (wA : w∈A)
    (missing : dist x w∉top K (lengths A)) (high : r∈top K (lengths A)) : dist x w<r := by
  by_cases same : x=w
  · simpa [same] using top_positive high
  by_contra! ge
  apply missing
  apply mem_top.mpr
  refine ⟨length_mem xA wA same,lt_of_le_of_lt ?_ (mem_top.mp high).2⟩
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,lt_of_le_of_lt ge (mem_filter.mp hv).2⟩

/-- Uniform deterministic incidence excess of any palette of q upper-ranked
actual Euclidean distances, for every selected set of centres. -/
theorem upper_palette_excess (A W : Finset Plane) (sub : W⊆A) (K : ℕ) (pos : 0<K)
    (P : Finset ℝ) (palette : P⊆top K (lengths A)) :
    (∑x∈A,((W.filter (fun w=>dist x w∈P)).card-1)) ≤
      (64*P.card^2*K^2+16*P.card*K)*W.card := by
  classical
  let T := top K (lengths A)
  let J := 8*K^2
  let nbs (U : Finset ℝ) (x : Plane) := (W.filter (fun w=>dist x w∈U)).card
  let H := A.filter (fun x=>J≤nbs T x)
  let L := A\H
  have hsub : H⊆A := filter_subset _ _
  have both : H∪W⊆A := union_subset hsub sub
  have cBoth : (H∪W).card≤W.card+H.card := by simpa only [Nat.add_comm] using card_union_le H W
  have positive (r : ℝ) (hr : r∈T) : 0<r := top_positive hr
  have heavyCost : J*H.card≤(4*K^2)*(W.card+H.card) := by
    calc
      _ = ∑_x∈H,J := by simp [Nat.mul_comm]
      _ ≤ ∑x∈H,nbs T x := sum_le_sum (fun x hx=>(mem_filter.mp hx).2)
      _ ≤ ∑d∈T,(edges (H∪W) d).card := local_rank_rows H W T positive
      _ ≤ (4*K^2)*(H∪W).card := all_upper_rows A _ both K
      _ ≤ _ := Nat.mul_le_mul_left _ cBoth
  have hc : H.card≤W.card := Erdos132.FiniteVisibility.heavy_card K H.card W.card pos heavyCost
  have dense : (∑x∈H,(nbs P x-1))≤16*K*P.card*W.card := by
    calc
      _ ≤ ∑x∈H,nbs P x := sum_le_sum (fun _ _=>Nat.sub_le _ _)
      _ ≤ ∑d∈P,(edges (H∪W) d).card := local_rank_rows H W P (fun r hr=>positive r (palette hr))
      _ ≤ ∑_d∈P,2*(4*(K-1)+1)*(H∪W).card := by
        apply sum_le_sum
        intro d hd
        exact row_on_subset both (palette hd)
      _ = P.card*(2*(4*(K-1)+1)*(H∪W).card) := by simp
      _ ≤ P.card*(2*(4*K)*(2*W.card)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul
        · have kBound : (4*(K-1)+1)≤4*K := by omega
          exact Nat.mul_le_mul_left 2 kBound
        · omega
      _ = _ := by ring
  have light : (∑x∈L,(nbs P x-1))≤8*P.card^2*J*W.card := by
    apply light_actual L W P T J (by dsimp [J]; positivity)
    · intro x hx
      obtain ⟨xA,notH⟩ := mem_sdiff.mp hx
      have smaller : ¬J≤nbs T x := fun h=>notH (mem_filter.mpr ⟨xA,h⟩)
      change nbs T x ≤ J
      omega
    · intro x hx w hw missing d hd
      exact below_top (mem_sdiff.mp hx).1 (sub hw) missing (palette hd)
  have split := Finset.sum_sdiff (f:=fun x=>nbs P x-1) hsub
  change (∑x∈L,(nbs P x-1))+(∑x∈H,(nbs P x-1))=∑x∈A,(nbs P x-1) at split
  apply Erdos132.FiniteVisibility.excess_bound P.card K W.card _ _ _ split.ge light
  exact dense

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.all_upper_rows
#print axioms PinnedPencils.Linear.upper_palette_excess
