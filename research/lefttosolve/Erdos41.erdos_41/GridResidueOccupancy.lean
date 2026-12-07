module
prelude
public import FiniteAffineResidue
public import AdditiveGrid2048
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.Pairwise

@[expose] public section
namespace Erdos41.GridResidueOccupancy
open FiniteAffineResidue

theorem certified (t : Nat) (ht : 0<t) : OffsetAt (2^45) 17769884893 t := by
  intro image inj unique
  open AdditiveGrid2048 in
    have h := grid.offsetViolation 1 1 t (t^3) ht (Nat.pow_pos ht) (by decide)
      (by decide) rfl separates image
      (by simpa only [endpoints.1,endpoints.2.1,Nat.mul_zero] using inj)
      (by simpa only [endpoints.1,endpoints.2.1,Nat.mul_zero] using unique)
  simpa only [AdditiveGrid2048.endpoints.1,AdditiveGrid2048.endpoints.2.1,
    AdditiveGrid2048.endpoints.2.2,Nat.mul_zero,Nat.one_mul] using h

/-- The actual one-based ranks in the residue class, including the last rank n. -/
def ranks (a : Nat → Nat) (origin q r n : Nat) : List Nat :=
  (List.range' 1 n).filter (fun i => decide ((a i-origin)%q=r))

private def position (xs : List Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if h : i<xs.length then xs[i] else n+(i-xs.length)+1

private theorem enumerate (a : Nat → Nat) (origin q r n : Nat) :
    let xs := ranks a origin q r n
    let pos := position xs n
    (∀i,pos i<pos (i+1)) ∧ pos xs.length≤n ∧
      ∀i,0<i → i≤xs.length →
        0<pos i ∧ pos i≤n ∧ (a (pos i)-origin)%q=r := by
  let xs := ranks a origin q r n
  have spec (j : Nat) (hj : j<xs.length) :
      0<xs[j] ∧ xs[j]≤n ∧ (a xs[j]-origin)%q=r := by
    have mem := List.getElem_mem hj
    change xs[j]∈(List.range' 1 n).filter _ at mem
    obtain ⟨h,p⟩ := List.mem_filter.mp mem
    have h' := List.mem_range'_1.mp h
    have p' : (a xs[j]-origin)%q=r := of_decide_eq_true p
    exact ⟨by omega,by omega,p'⟩
  have sorted : xs.Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range' (s:=1) (n:=n))
  have sel (i : Nat) (lo : 0<i) (hi : i≤xs.length) :
      0<position xs n i ∧ position xs n i≤n ∧ (a (position xs n i)-origin)%q=r := by
    cases i with
    | zero => omega
    | succ j =>
      have hj : j<xs.length := by omega
      simpa only [position,dif_pos hj] using spec j hj
  change (∀i,position xs n i<position xs n (i+1)) ∧ position xs n xs.length≤n ∧ _
  refine ⟨?_,?_,sel⟩
  · intro i
    cases i with
    | zero =>
      by_cases h : 0<xs.length
      · simpa only [position,dif_pos h] using (spec 0 h).1
      · simp only [position,dif_neg h]; omega
    | succ j =>
      by_cases hnext : j+1<xs.length
      · have h : j<xs.length := by omega
        simpa only [position,dif_pos h,dif_pos hnext] using
          (List.pairwise_iff_getElem.mp sorted j (j+1) h hnext (by omega))
      · by_cases h : j<xs.length
        · have bounded := (spec j h).2.1
          simp only [position,dif_pos h,dif_neg hnext]
          omega
        · simp only [position,dif_neg h,dif_neg hnext]
          omega
  · cases h : xs.length with
    | zero => simp only [position]; omega
    | succ j =>
      have b := (sel (j+1) (by omega) (by omega)).2.1
      exact b

/-- With q at least the cubic coefficient, a residue with m occupants loses
more than 17,769,884,893 ranks per complete group of 2^45 occupants. -/
theorem occupants (a : Nat → Nat) (origin q r n : Nat)
    (qpos : 0<q)
    (inject : ∀ i j,0<i → i≤n → 0<j → j≤n → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃j,0<j ∧ j≤n ∧ a j=x))
    (above : ∀i,0<i → i≤n → origin≤a i)
    (height : ∀i,0<i → i≤n → a i≤q*i^3+origin)
    (large : 2^45≤(ranks a origin q r n).length) :
    let m := (ranks a origin q r n).length
    17769884893*(m/2^45)<n-m := by
  let xs := ranks a origin q r n
  let m := xs.length
  let k := n-m
  have len : m≤n := by
    have h := List.length_filter_le (fun i => decide ((a i-origin)%q=r)) (List.range' 1 n)
    simpa only [m,xs,ranks,List.length_range'] using h
  have nk : m+k=n := by dsimp [k]; omega
  let pos := position xs n
  obtain ⟨inc,last,spec⟩ := enumerate a origin q r n
  have tl : 0<m/2^45 := by change 2^45≤m at large; omega
  have fit : m/2^45*2^45≤m := Nat.div_mul_le_self _ _
  have main := omitted (fun x => ∃j,0<j ∧ j≤n ∧ a j=x) a pos q r origin m k
    (2^45) 17769884893 (m/2^45) qpos (certified _ tl) fit unique
    (fun j lo hi => ⟨j,lo,nk ▸ hi,rfl⟩)
    (fun i j il ih jl jh => inject i j il (nk ▸ ih) jl (nk ▸ jh)) inc (nk.symm ▸ last)
    (fun j lo hi => height j lo (nk ▸ hi))
    (fun i lo hi => above _ (spec i lo hi).1 (spec i lo hi).2.1)
    (fun i lo hi => (spec i lo hi).2.2)
  simpa only [Nat.mul_comm 17769884893] using main

end Erdos41.GridResidueOccupancy
#print axioms Erdos41.GridResidueOccupancy.certified
#print axioms Erdos41.GridResidueOccupancy.occupants
