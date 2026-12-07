module
prelude
public import AdditiveGrid1000Rows000
public import AdditiveGrid1000Rows014
public import AdditiveGrid1000Rows028
public import AdditiveGrid1000Rows042
public import AdditiveGrid1000Rows056
public import AdditiveGrid1000Rows070
public import AdditiveGrid1000Rows084
public import AdditiveGrid1000Rows098
public import AdditiveGrid1000Rows112
public import AdditiveGrid1000Rows126
public import AdditiveGrid1000Rows140
public import AdditiveGrid1000Rows154
public import AdditiveGrid1000Rows168
public import AdditiveGrid1000Rows182
public import AdditiveGrid1000Rows196
public import AdditiveGrid1000Rows210
public import AdditiveGrid1000Rows224
public import AdditiveGrid1000Rows238
public import AdditiveGrid1000Rows252
public import AdditiveGrid1000Rows266
public import AdditiveGrid1000Rows280
public import AdditiveGrid1000Rows294
public import AdditiveGrid1000Rows308
public import AdditiveGrid1000Rows322
public import AdditiveGrid1000Rows336
public import AdditiveGrid1000Rows350
public import AdditiveGrid1000Rows364
public import AdditiveGrid1000Rows378
public import AdditiveGrid1000Rows392
public import AdditiveGrid1000Rows406
public import AdditiveGrid1000Rows420
public import AdditiveGrid1000Rows434
public import AdditiveGrid1000Rows448
public import AdditiveGrid1000Rows462
public import AdditiveGrid1000Rows476
public import AdditiveGrid1000Rows490
public import AdditiveGrid1000Rows504
public import AdditiveGrid1000Rows518
public import AdditiveGrid1000Rows532
public import AdditiveGrid1000Rows546
public import AdditiveGrid1000Rows560
public import AdditiveGrid1000Rows574
public import AdditiveGrid1000Rows588
public import AdditiveGrid1000Rows602
public import AdditiveGrid1000Rows616
public import AdditiveGrid1000Rows630
public import AdditiveGrid1000Rows644
public import AdditiveGrid1000Rows658
public import AdditiveGrid1000Rows672
public import AdditiveGrid1000Rows686
public import AdditiveRunExtraction
public import AdditiveChargedShell

@[expose] public section
namespace Erdos41.AdditiveGrid1000
open AdditiveGrid1000Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

private theorem row_audit (j : Nat) (hj : j<J) : rowScore j=(expected j:Int) := by
  change j<695 at hj
  by_cases h350 : j<350
  · by_cases h168 : j<168
    · by_cases h84 : j<84
      · by_cases h42 : j<42
        · by_cases h14 : j<14
          · exact rows_0 j (by omega) (by omega)
          · by_cases h28 : j<28
            · exact rows_14 j (by omega) (by omega)
            · exact rows_28 j (by omega) (by omega)
        · by_cases h56 : j<56
          · exact rows_42 j (by omega) (by omega)
          · by_cases h70 : j<70
            · exact rows_56 j (by omega) (by omega)
            · exact rows_70 j (by omega) (by omega)
      · by_cases h126 : j<126
        · by_cases h98 : j<98
          · exact rows_84 j (by omega) (by omega)
          · by_cases h112 : j<112
            · exact rows_98 j (by omega) (by omega)
            · exact rows_112 j (by omega) (by omega)
        · by_cases h140 : j<140
          · exact rows_126 j (by omega) (by omega)
          · by_cases h154 : j<154
            · exact rows_140 j (by omega) (by omega)
            · exact rows_154 j (by omega) (by omega)
    · by_cases h252 : j<252
      · by_cases h210 : j<210
        · by_cases h182 : j<182
          · exact rows_168 j (by omega) (by omega)
          · by_cases h196 : j<196
            · exact rows_182 j (by omega) (by omega)
            · exact rows_196 j (by omega) (by omega)
        · by_cases h224 : j<224
          · exact rows_210 j (by omega) (by omega)
          · by_cases h238 : j<238
            · exact rows_224 j (by omega) (by omega)
            · exact rows_238 j (by omega) (by omega)
      · by_cases h294 : j<294
        · by_cases h266 : j<266
          · exact rows_252 j (by omega) (by omega)
          · by_cases h280 : j<280
            · exact rows_266 j (by omega) (by omega)
            · exact rows_280 j (by omega) (by omega)
        · by_cases h322 : j<322
          · by_cases h308 : j<308
            · exact rows_294 j (by omega) (by omega)
            · exact rows_308 j (by omega) (by omega)
          · by_cases h336 : j<336
            · exact rows_322 j (by omega) (by omega)
            · exact rows_336 j (by omega) (by omega)
  · by_cases h518 : j<518
    · by_cases h434 : j<434
      · by_cases h392 : j<392
        · by_cases h364 : j<364
          · exact rows_350 j (by omega) (by omega)
          · by_cases h378 : j<378
            · exact rows_364 j (by omega) (by omega)
            · exact rows_378 j (by omega) (by omega)
        · by_cases h406 : j<406
          · exact rows_392 j (by omega) (by omega)
          · by_cases h420 : j<420
            · exact rows_406 j (by omega) (by omega)
            · exact rows_420 j (by omega) (by omega)
      · by_cases h476 : j<476
        · by_cases h448 : j<448
          · exact rows_434 j (by omega) (by omega)
          · by_cases h462 : j<462
            · exact rows_448 j (by omega) (by omega)
            · exact rows_462 j (by omega) (by omega)
        · by_cases h490 : j<490
          · exact rows_476 j (by omega) (by omega)
          · by_cases h504 : j<504
            · exact rows_490 j (by omega) (by omega)
            · exact rows_504 j (by omega) (by omega)
    · by_cases h602 : j<602
      · by_cases h560 : j<560
        · by_cases h532 : j<532
          · exact rows_518 j (by omega) (by omega)
          · by_cases h546 : j<546
            · exact rows_532 j (by omega) (by omega)
            · exact rows_546 j (by omega) (by omega)
        · by_cases h574 : j<574
          · exact rows_560 j (by omega) (by omega)
          · by_cases h588 : j<588
            · exact rows_574 j (by omega) (by omega)
            · exact rows_588 j (by omega) (by omega)
      · by_cases h644 : j<644
        · by_cases h616 : j<616
          · exact rows_602 j (by omega) (by omega)
          · by_cases h630 : j<630
            · exact rows_616 j (by omega) (by omega)
            · exact rows_630 j (by omega) (by omega)
        · by_cases h672 : j<672
          · by_cases h658 : j<658
            · exact rows_644 j (by omega) (by omega)
            · exact rows_658 j (by omega) (by omega)
          · by_cases h686 : j<686
            · exact rows_672 j (by omega) (by omega)
            · exact rows_686 j (by omega) (by omega)

theorem signal_eq : ChargedGeometricCertificate.signal J K V G selection=(37718377425699922406737874513325848027576:Int) := by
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
  Q := 13525888750674137713792
  testCost := 13134963078154904758981234674019683648121288779467934783089
  lowSignal := 37718377425699922406737874513325848027576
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

theorem endpoints : grid.K grid.J=0 ∧ grid.K 0=2^45 ∧ grid.rankShift=36650387592 := by decide +kernel

theorem displaced (t : Nat) (ht : 0<t) (image : Nat → Nat)
    (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x)) :
    ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*36650387592)^3<image i := by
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
    (N : Nat) (long : 2254145438491136≤N) :
    ∃i,0<i ∧ i+N/1000≤N ∧ ∀j,i≤j → j≤i+N/1000 → j^3<image j := by
  have start : 64*((2:Nat)^45+36650387592)=2254145438491136 := by decide +kernel
  have late : 64*((2:Nat)^45+36650387592)≤N := by rw [start]; exact long
  apply AdditiveRunExtraction.prefix_block (2^45) 36650387592 1000 (by decide) (by decide) (by decide +kernel)
    (fun j => j^3<image j) _ N late
  intro t ht
  obtain ⟨i,lo,hi,large⟩ := displaced t ht image inj unique
  exact ⟨i,lo,hi,AdditiveRunExtraction.interval image ordered i _ large⟩

private theorem shifted (image : Nat → Nat) (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x)) (m t : Nat) (ht : 0<t) :
    ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*36650387592)^3<image (m+i) := by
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
    (large : 64*36650387592≤m) :
    ∃u,m<u ∧ u+m≤1938*m ∧ ∀j,u≤j → j≤u+m → j^3<image j := by
  simpa only [Nat.one_mul] using
    AdditiveRunExtraction.moving (2^45) 36650387592 1 1938
      (by decide) (by decide +kernel) image ordered (shifted image inj unique) m large

end Erdos41.AdditiveGrid1000
#print axioms Erdos41.AdditiveGrid1000.signal_eq
#print axioms Erdos41.AdditiveGrid1000.displaced
#print axioms Erdos41.AdditiveGrid1000.every_prefix
#print axioms Erdos41.AdditiveGrid1000.moving_blocks
