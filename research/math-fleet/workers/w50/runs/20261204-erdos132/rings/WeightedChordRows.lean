import IndexedRingWeights
import RegularChordWeights

namespace Erdos132.WeightedChordRows

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.IndexedRingWeights (internalSectors crossSectors)
open Erdos132.RegularChordOrder (sqChord count)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

private theorem partition {α β : Type*} [Fintype β] (A : Finset α) (f : α → ℝ) (g : β → ℝ)
    (unique : Function.Injective g) (cover : ∀ a ∈ A, ∃ i : β, g i = f a) (w : ℝ) :
    (A.filter (fun a => f a=w)).card =
      ∑ i : β, if g i=w then (A.filter (fun a => f a=g i)).card else 0 := by
  classical
  by_cases yes : ∃ i, g i=w
  · obtain ⟨i,rfl⟩ := yes
    simp [unique.eq_iff]
  · have none (i : β) : g i ≠ w := fun eq => yes ⟨i,eq⟩
    have empty : A.filter (fun a => f a=w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hin,eq⟩ := mem_filter.mp ha
      obtain ⟨i,hi⟩ := cover a hin
      exact none i (hi.trans eq)
    simp [none,empty]

def axis (n p i : ℕ) : Prop := (i=0 ∧ p=0) ∨ 2*i+p=n

noncomputable def internalRows (n : ℕ) (r w : ℝ) : ℕ :=
  ∑ i : Fin (n/2), if sqChord n 0 r r (i.val+1)=w then
    (if 2*(i.val+1)=n then n/2 else n) else 0

noncomputable def crossRows (n m p : ℕ) (r s w : ℝ) : ℕ :=
  ∑ i : Fin (count n p), if sqChord n p r s i.val=w then (if axis n p i.val then m else 2*m) else 0

theorem internal_sector_sum {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) (w : ℝ) :
    internalSectors n r w =
      ∑ i : Fin (n/2), if sqChord n 0 r r (i.val+1)=w then
        (if 2*(i.val+1)=n then 1 else 2) else 0 := by
  classical
  let A := (univ : Finset (Fin n)).filter (fun k => k.val ≠ 0)
  let f := fun k : Fin n => sqChord n 0 r r k.val
  let g := fun i : Fin (n/2) => sqChord n 0 r r (i.val+1)
  have cover (k : Fin n) (hk : k ∈ A) : ∃ i : Fin (n/2), g i=f k := by
    have inSet : f k ∈ Erdos132.RegularChordOrder.internalSpectrum n r := mem_image.mpr
      ⟨k.val,mem_erase.mpr ⟨(mem_filter.mp hk).2,mem_range.mpr k.isLt⟩,rfl⟩
    rw [Erdos132.RegularChordOrder.internal_image hn] at inSet
    obtain ⟨i,_,eq⟩ := mem_image.mp inSet
    exact ⟨i,eq⟩
  have as_filter (x : ℝ) : A.filter (fun k => f k=x) =
      (univ : Finset (Fin n)).filter (fun k => k.val ≠ 0 ∧ sqChord n 0 r r k.val=x) := by
    ext k
    simp only [A,f,mem_filter,mem_univ,true_and]
  have main := partition A f g (Erdos132.RegularChordOrder.internal_strict (n:=n) (r:=r) (by omega) hr).injective cover w
  unfold internalSectors
  rw [←as_filter,main]
  apply sum_congr rfl
  intro i _
  rw [as_filter]
  exact congrArg (fun v : ℕ => if g i=w then v else 0)
    (Erdos132.RegularChordOrder.internal_square_weight hn hr i)

theorem cross_sector_sum {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (w : ℝ) :
    crossSectors n p r s w =
      ∑ i : Fin (count n p), if sqChord n p r s i.val=w then
        (if axis n p i.val then 1 else 2) else 0 := by
  classical
  let f := fun k : Fin n => sqChord n p r s k.val
  let g := fun i : Fin (count n p) => sqChord n p r s i.val
  have cover (k : Fin n) (_ : k ∈ (univ : Finset (Fin n))) : ∃ i : Fin (count n p), g i=f k := by
    have hit : f k ∈ Erdos132.RegularChordOrder.crossSpectrum n p r s :=
      mem_image.mpr ⟨k.val,mem_range.mpr k.isLt,rfl⟩
    rw [Erdos132.RegularChordOrder.cross_image hn hp] at hit
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    exact ⟨i,eq⟩
  have main := partition univ f g (Erdos132.RegularChordOrder.chord_strict (n:=n) (p:=p) (r:=r) (s:=s) (by omega) hp hr hs).injective cover w
  change ((univ : Finset (Fin n)).filter (fun k => f k=w)).card = _
  rw [main]
  apply sum_congr rfl
  intro i _
  have weights : ((univ : Finset (Fin n)).filter (fun k => f k=g i)).card =
      (if axis n p i.val then 1 else 2) := by
    have exactWeight := Erdos132.RegularChordOrder.cross_square_weight hn hp hr hs i
    by_cases onAxis : axis n p i.val
    · rw [if_pos onAxis]
      have condition : (i.val=0 ∧ p=0) ∨ 2*i.val+p=n := onAxis
      simpa only [f,g,if_pos condition] using exactWeight
    · rw [if_neg onAxis]
      have condition : ¬((i.val=0 ∧ p=0) ∨ 2*i.val+p=n) := onAxis
      simpa only [f,g,if_neg condition] using exactWeight
  exact congrArg (fun v : ℕ => if g i=w then v else 0) weights

/-- A one-sided internal row contributes n unordered pairs, except that a
single antipodal row contributes n/2. -/
theorem double_internal {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) (w : ℝ) :
    2*internalRows n r w = internalSectors n r w*n := by
  classical
  rw [internal_sector_sum hn hr,internalRows,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hit : sqChord n 0 r r (i.val+1)=w
  · by_cases fixed : 2*(i.val+1)=n
    · simp only [if_pos hit,if_pos fixed,one_mul]
      omega
    · simp [hit,fixed]
  · simp [hit]

/-- Each cross row contributes m unordered pairs at a reflection axis and
2m otherwise. -/
theorem cross_count {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (m : ℕ) (w : ℝ) :
    crossSectors n p r s w*m = crossRows n m p r s w := by
  classical
  rw [cross_sector_sum hn hp hr hs,crossRows,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hit : sqChord n p r s i.val=w <;> by_cases fixed : axis n p i.val <;> simp [hit,fixed]

/-- Exact Euclidean unordered distance multiplicity as a sum over the
one-sided chord lists, valid for both parities simultaneously of the
polygon orders and for every positive distance. -/
theorem aligned_physical_rows (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ d : ℝ, 0 < d →
      pairMultiplicity (P.outer n ∪ P.inner m) d =
        internalRows n ‖P.outerScale‖ (d^2)+internalRows m ‖P.base‖ (d^2)+
        crossRows n m p ‖P.outerScale‖ ‖P.base‖ (d^2) := by
  obtain ⟨p,hp,measure⟩ := Erdos132.IndexedRingWeights.aligned_multiplicity P n m divides aligned
  refine ⟨p,hp,?_⟩
  intro d hd
  have out := norm_pos_iff.mpr P.outer_ne
  have inn := norm_pos_iff.mpr P.base_ne
  rw [measure d hd,←double_internal hn out,←double_internal hm inn,cross_count hn hp out inn]
  omega

theorem singleton_internal (r w : ℝ) : internalSectors 1 r w = 0 ∧ internalRows 1 r w = 0 := by
  classical
  constructor
  · unfold internalSectors
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have bound := i.isLt
    exact (mem_filter.mp hi).2.1 (by omega)
  · unfold internalRows
    apply Finset.sum_eq_zero
    intro i _
    exact Fin.elim0 i

/-- The same doubled internal-row identity holds for a singleton polygon:
the list and all nonidentity sector counts are empty. -/
theorem double_internal_positive {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) (w : ℝ) :
    2*internalRows n r w = internalSectors n r w*n := by
  by_cases large : 2 ≤ n
  · exact double_internal large hr w
  · have pos := Nat.pos_of_ne_zero (NeZero.ne n)
    have one : n=1 := by omega
    subst n
    obtain ⟨sectors,rows⟩ := singleton_internal r w
    rw [sectors,rows]

/-- The general weighted formula allows the smaller polygon to consist of
one site. Its internal sum is then exactly zero. -/
theorem aligned_rows_with_singleton (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ d : ℝ, 0 < d →
      pairMultiplicity (P.outer n ∪ P.inner m) d =
        internalRows n ‖P.outerScale‖ (d^2)+internalRows m ‖P.base‖ (d^2)+
        crossRows n m p ‖P.outerScale‖ ‖P.base‖ (d^2) := by
  obtain ⟨p,hp,measure⟩ := Erdos132.IndexedRingWeights.aligned_multiplicity P n m divides aligned
  refine ⟨p,hp,?_⟩
  intro d hd
  have out := norm_pos_iff.mpr P.outer_ne
  have inn := norm_pos_iff.mpr P.base_ne
  rw [measure d hd,←double_internal hn out,←double_internal_positive inn,cross_count hn hp out inn]
  omega

end Erdos132.WeightedChordRows
#print axioms Erdos132.WeightedChordRows.internal_sector_sum
#print axioms Erdos132.WeightedChordRows.cross_sector_sum
#print axioms Erdos132.WeightedChordRows.double_internal
#print axioms Erdos132.WeightedChordRows.cross_count
#print axioms Erdos132.WeightedChordRows.aligned_physical_rows
#print axioms Erdos132.WeightedChordRows.singleton_internal
#print axioms Erdos132.WeightedChordRows.double_internal_positive
#print axioms Erdos132.WeightedChordRows.aligned_rows_with_singleton
