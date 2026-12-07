module
prelude
public import AdditiveGrid2048Rows000
public import AdditiveGrid2048Rows014
public import AdditiveGrid2048Rows028
public import AdditiveGrid2048Rows042
public import AdditiveGrid2048Rows056
public import AdditiveGrid2048Rows070
public import AdditiveGrid2048Rows084
public import AdditiveGrid2048Rows098
public import AdditiveGrid2048Rows112
public import AdditiveGrid2048Rows126
public import AdditiveGrid2048Rows140
public import AdditiveRunExtraction
public import AdditiveChargedShell

@[expose] public section
namespace Erdos41.AdditiveGrid2048
open AdditiveGrid2048Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

private theorem row_audit (j : Nat) (hj : j<J) : rowScore j=(expected j:Int) := by
  change j<149 at hj
  by_cases h70 : j<70
  · by_cases h28 : j<28
    · by_cases h14 : j<14
      · exact rows_0 j (by omega) (by omega)
      · exact rows_14 j (by omega) (by omega)
    · by_cases h42 : j<42
      · exact rows_28 j (by omega) (by omega)
      · by_cases h56 : j<56
        · exact rows_42 j (by omega) (by omega)
        · exact rows_56 j (by omega) (by omega)
  · by_cases h112 : j<112
    · by_cases h84 : j<84
      · exact rows_70 j (by omega) (by omega)
      · by_cases h98 : j<98
        · exact rows_84 j (by omega) (by omega)
        · exact rows_98 j (by omega) (by omega)
    · by_cases h126 : j<126
      · exact rows_112 j (by omega) (by omega)
      · by_cases h140 : j<140
        · exact rows_126 j (by omega) (by omega)
        · exact rows_140 j (by omega) (by omega)

theorem signal_eq : ChargedGeometricCertificate.signal J K V G selection=(43915017455646146733315677206669647:Int) := by
  unfold ChargedGeometricCertificate.signal
  rw [WindowEnergyExpansion.total_pairs]
  change IntegerHistogram.total rowScore (List.range J)=_
  have eq := FiniteRankWeightTest.total_congr (List.range J) rowScore (fun j => (expected j:Int))
    (fun j h => row_audit j (List.mem_range.mp h))
  rw [eq]
  decide +kernel

def grid : AdditiveChargedShell.Grid where
  J := J
  K := K
  C := C
  V := V
  T := T
  rankCap := cap
  rankShift := shift
  G := G
  selection := selection
  H := H
  top := top
  maxFourth := M
  Q := 7790419066623828225
  testCost := 30841960824480371357127161934411016300012384764407
  lowSignal := 43915017455646146733315677206669647
  K_down := K_down
  G_up := G_up
  maximum := maximum
  budget := fun j _ k _ => budget j k
  fits := fits
  selected := fun j _ k _ u e => selected j k u e
  cube := fun _ => rfl
  charge := by decide +kernel
  norm := by decide +kernel
  lower := Int.le_of_eq signal_eq.symm

theorem separates : grid.Separates 1 1 := by
  unfold AdditiveChargedShell.Grid.Separates
  decide +kernel

theorem endpoints : grid.K grid.J=0 ∧ grid.K 0=2^45 ∧ grid.rankShift=17769884893 := by decide +kernel

theorem displaced (t : Nat) (ht : 0<t) (image : Nat → Nat)
    (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x)) :
    ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*17769884893)^3<image i := by
  have localUnique : ListTripleBridge.Unique (fun x => ∃i,t*grid.K grid.J<i ∧ i≤t*grid.K 0 ∧ image i=x) := by
    have includeSite (x : Nat) (ex : ∃i,t*grid.K grid.J<i ∧ i≤t*grid.K 0 ∧ image i=x) : ∃i,image i=x := by
      obtain ⟨i,_,_,e⟩ := ex
      exact ⟨i,e⟩
    intro a b sa sb la lb eq
    exact unique a b (fun x h => includeSite x (sa x h)) (fun x h => includeSite x (sb x h)) la lb eq
  have v := grid.offsetViolation 1 1 t (t^3) ht (Nat.pow_pos ht) (by decide) (by decide) rfl separates image
    (fun i j _ _ _ _ => inj i j) localUnique
  simpa only [endpoints.1,endpoints.2.1,endpoints.2.2,Nat.mul_zero,Nat.one_mul] using v

/-- Every sufficiently long initial interval contains a consecutive run of
strict cubic deadline violations. Rank zero is excluded from the conclusion. -/
theorem every_prefix (image : Nat → Nat) (ordered : ∀i j,i≤j → image i≤image j)
    (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x))
    (N : Nat) (long : 2252937086318400≤N) :
    ∃i,0<i ∧ i+N/2048≤N ∧ ∀j,i≤j → j≤i+N/2048 → j^3<image j := by
  have start : 64*((2:Nat)^45+17769884893)=2252937086318400 := by decide +kernel
  have late : 64*((2:Nat)^45+17769884893)≤N := by rw [start]; exact long
  apply AdditiveRunExtraction.prefix_block (2^45) 17769884893 2048 (by decide) (by decide) (by decide +kernel)
    (fun j => j^3<image j) _ N late
  intro t ht
  obtain ⟨i,lo,hi,large⟩ := displaced t ht image inj unique
  exact ⟨i,lo,hi,AdditiveRunExtraction.interval image ordered i _ large⟩

private theorem shifted (image : Nat → Nat) (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x)) (m t : Nat) (ht : 0<t) :
    ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*17769884893)^3<image (m+i) := by
  apply displaced t ht (fun i => image (m+i))
  · intro i j eq
    have := inj _ _ eq
    omega
  · intro xs ys xa ya xl yl eq
    have within (x : Nat) (mem : ∃i,image (m+i)=x) : ∃i,image i=x := by
      obtain ⟨i,hi⟩ := mem
      exact ⟨m+i,hi⟩
    exact unique xs ys (fun x h => within x (xa x h)) (fun x h => within x (ya x h)) xl yl eq

/-- Every multiplicative window has a whole interval of length at least
one more than the starting rank. -/
theorem moving_blocks (image : Nat → Nat) (ordered : ∀i j,i≤j → image i≤image j)
    (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x)) (m : Nat)
    (large : 64*17769884893≤m) :
    ∃u,m<u ∧ u+m≤3993*m ∧ ∀j,u≤j → j≤u+m → j^3<image j := by
  simpa only [Nat.one_mul] using
    AdditiveRunExtraction.moving (2^45) 17769884893 1 3993
      (by decide) (by decide +kernel) image ordered (shifted image inj unique) m large

end Erdos41.AdditiveGrid2048
#print axioms Erdos41.AdditiveGrid2048.signal_eq
#print axioms Erdos41.AdditiveGrid2048.displaced
#print axioms Erdos41.AdditiveGrid2048.every_prefix
#print axioms Erdos41.AdditiveGrid2048.moving_blocks
