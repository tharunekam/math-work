import BoardCorners
import Zones
namespace PentominoPhysicalZones
open PentominoNineHoles
open PentominoHoleExclusions

def zoneHoles (n : Nat) (H : Finset (Nat × Nat)) (z : Zone) :=
  H.filter (fun p => locate n p=z)

theorem zone_card (n : Nat) (H : Finset (Nat × Nat)) (z : Zone) :
    (zoneHoles n H z).card=countZone n H.toList z := by
  classical
  let l := H.toList.filter (fun p => decide (locate n p=z))
  have same : l.toFinset=zoneHoles n H z := by
    ext p
    simp [l,zoneHoles]
  have distinct : l.Nodup := H.nodup_toList.filter _
  rw [←same,List.toFinset_card_of_nodup distinct]
  rfl

def cornerZone (s t : Bool) :=
  if s then (if t then Zone.se else .sw) else (if t then .ne else .nw)

theorem registered_point_zone {n : Nat} (large : 30≤n) (s t : Bool) (i : Fin 81) :
    locate n (cornerPoint n s t i)=cornerZone s t := by
  have hi := i.isLt
  have a : i.val/9<15 := by omega
  have b : i.val%9<15 := by omega
  have af : ¬n-1-i.val/9<15 := by omega
  have bf : ¬n-1-i.val%9<15 := by omega
  have ar : n≤n-1-i.val/9+15 := by omega
  have br : n≤n-1-i.val%9+15 := by omega
  cases s <;> cases t <;> simp [locate,cornerPoint,cornerZone,a,b,af,bf,ar,br]

theorem zone_contains_registered {n : Nat} (large : 30≤n) (H : Finset (Nat × Nat)) (s t : Bool) :
    actualCorner n H s t ⊆ zoneHoles n H (cornerZone s t) := by
  intro p hp
  have used := actualCorner_subset n H s t hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨used,registered_point_zone large s t i⟩

theorem physical_double_corner {n : Nat} (large : 30≤n) (H : Finset (Nat × Nat)) (total : H.card=9)
    (each : ∀ s t, 2≤cornerCount n H s t) :
    let c := fun z => (zoneHoles n H z).card
    (c .nw=2 ∧ c .ne=2 ∧ c .sw=2 ∧ c .west=0 ∧ c .north=0) ∨
    (c .ne=2 ∧ c .se=2 ∧ c .nw=2 ∧ c .north=0 ∧ c .east=0) ∨
    (c .se=2 ∧ c .sw=2 ∧ c .ne=2 ∧ c .east=0 ∧ c .south=0) ∨
    (c .sw=2 ∧ c .nw=2 ∧ c .se=2 ∧ c .south=0 ∧ c .west=0) := by
  have lower (s t : Bool) : 2≤countZone n H.toList (cornerZone s t) := by
    have subset := Finset.card_le_card (zone_contains_registered large H s t)
    rw [actualCorner_card (by omega),zone_card] at subset
    exact Nat.le_trans (each s t) subset
  have len : H.toList.length≤9 := by simpa [Finset.length_toList,total]
  simpa only [zone_card] using some_usable_corner n H.toList len
    (lower false false) (lower false true) (lower true true) (lower true false)

theorem zone_zero {n : Nat} {H : Finset (Nat × Nat)} {z : Zone}
    (zero : (zoneHoles n H z).card=0) {p : Nat × Nat} (whereAt : locate n p=z) : p∉H := by
  intro h
  have mem : p∈zoneHoles n H z := Finset.mem_filter.mpr ⟨h,whereAt⟩
  rw [Finset.card_eq_zero.mp zero] at mem
  exact Finset.notMem_empty _ mem

end PentominoPhysicalZones

#print axioms PentominoPhysicalZones.zone_contains_registered
#print axioms PentominoPhysicalZones.physical_double_corner
#print axioms PentominoPhysicalZones.zone_zero
