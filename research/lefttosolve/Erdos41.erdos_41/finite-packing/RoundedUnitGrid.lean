module
prelude
public import RoundedUnitRowsA
public import RoundedUnitRowsB
public import RoundedUnitRowsC
public import RoundedUnitRowsD
public import RoundedUnitRowsE
public import RoundedUnitRowsF
public import RoundedUnitRowsG

@[expose] public section
namespace Erdos41.RoundedUnitGrid
open RankIntervals CubicGeometricCertificate RoundedUnitGridData
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
private theorem row_audit (j : Nat) (hj : j<J) : rowScore j=(expected j:Int) := by
  change j<133 at hj
  by_cases h63 : j<63
  · by_cases h21 : j<21
    · exact rows_0 j (by omega) (by omega)
    · by_cases h42 : j<42
      · exact rows_21 j (by omega) (by omega)
      · exact rows_42 j (by omega) (by omega)
  · by_cases h105 : j<105
    · by_cases h84 : j<84
      · exact rows_63 j (by omega) (by omega)
      · exact rows_84 j (by omega) (by omega)
    · by_cases h126 : j<126
      · exact rows_105 j (by omega) (by omega)
      · exact rows_126 j (by omega) (by omega)

theorem signal_eq : signal J K W G selection=(4869121516984789613947770735324926865697911982541532429800214713998508032:Int) := by
  unfold signal
  rw [WindowEnergyExpansion.total_pairs]
  change IntegerHistogram.total rowScore (List.range J)=_
  have equal := FiniteRankWeightTest.total_congr (List.range J) rowScore (fun j => (expected j:Int))
    (fun j h => row_audit j (List.mem_range.mp h))
  rw [equal]
  decide +kernel

theorem quartic_eq : quartic J K W=(6595474492870788538849520598387602084459093950464:Int) := by decide +kernel
theorem norm_eq : testNorm H J T G=(444764588827213627608010318932904432907018675540323176498236501795073896212119438486097962729472:Int) := by decide +kernel

theorem strict : noise H (K 0) (quartic J K W) M*testNorm H J T G <
    ((H:Int)*signal J K W G selection)^2 := by
  rw [signal_eq,quartic_eq,norm_eq]
  decide +kernel

theorem violation (image : Nat → Nat)
    (inj : ∀i j, K J<i → i≤K 0 → K J<j → j≤K 0 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,K J<i ∧ i≤K 0 ∧ image i=x)) :
    ∃i,K J<i ∧ i≤K 0 ∧ i^3<image i := by
  have limits (i j : Nat) (hj : j<J) (member : i∈members K j) : K J<i ∧ i≤K 0 := by
    obtain ⟨left,right⟩ := (RankIntervals.mem K j i).mp member
    have inside := K_down (j+1) J (by omega) (Nat.le_refl _)
    have outside := K_down 0 j (Nat.zero_le _) (by omega)
    omega
  have whole (i : Nat) (hi : i∈ranks K J) : K J<i ∧ i≤K 0 := by
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    exact limits i j (List.mem_range.mp hj) mem
  have isSite (x : Nat) (hx : x∈(ranks K J).map image) : ∃i,K J<i ∧ i≤K 0 ∧ image i=x := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    exact ⟨i,(whole i hi).1,(whole i hi).2,eq⟩
  have siteUnique : ListTripleBridge.Unique (fun x => x∈(ranks K J).map image) := by
    intro left right i j n m eq
    exact unique left right (fun x h => isSite x (i x h)) (fun x h => isSite x (j x h)) n m eq
  have forbidden := CubicGeometricCertificate.excludes H J top M K W cap T G selection
    K_down G_up maximum fits
    (fun j hj k hk u hs => selected j k u hj hk hs)
    strict image (fun i hi j hj => inj i j (whole i hi).1 (whole i hi).2
      (whole j hj).1 (whole j hj).2) siteUnique
  apply Classical.byContradiction
  intro no
  apply forbidden
  intro j hj i hi
  obtain ⟨left,right⟩ := limits i j hj hi
  have cap : image i≤i^3 := by
    by_cases yes : image i≤i^3
    · exact yes
    · exact False.elim (no ⟨i,left,right,by omega⟩)
  have rank := (RankIntervals.mem K j i).mp hi
  have cubeCap := Nat.pow_le_pow_left rank.2 3
  exact Nat.le_trans cap cubeCap


theorem endpoints : K J=2^69 ∧ K 0=2^88 := by decide +kernel

theorem explicit (image : Nat → Nat)
    (inj : ∀i j,2^69<i → i≤2^88 → 2^69<j → j≤2^88 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,2^69<i ∧ i≤2^88 ∧ image i=x)) :
    ∃i,2^69<i ∧ i≤2^88 ∧ i^3<image i := by
  simpa only [endpoints.1,endpoints.2] using violation image
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)

end Erdos41.RoundedUnitGrid
#print axioms Erdos41.RoundedUnitGrid.strict
#print axioms Erdos41.RoundedUnitGrid.explicit
