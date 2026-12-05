import EndpointAllocation

namespace MO515077.SignedPhysicalTransport

open MO515077.EndpointAllocation

/-- Integer row/column transfer for a physical relation with any number of
parents. The weights may already be restricted to a chosen set of children. -/
theorem mass_mono (f g : Nat → Nat) (n : Nat) (le : ∀ i, i < n → f i ≤ g i) :
    mass f n ≤ mass g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change mass f n + f n ≤ mass g n + g n
    exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

theorem exchange (w : Nat → Nat → Nat) (n m : Nat) :
    mass (fun i => mass (w i) m) n = mass (fun j => mass (fun i => w i j) n) m := by
  induction n with
  | zero =>
    change 0 = mass (fun _ => 0) m
    exact (mass_zero m).symm
  | succ n ih =>
    change mass (fun i => mass (w i) m) n + mass (w n) m =
      mass (fun j => mass (fun i => w i j) n + w n j) m
    rw [mass_add, ih]

theorem physical_hall (n m u v : Nat) (x y : Nat → Nat) (w : Nat → Nat → Nat)
    (supply : ∀ i, i < n → u*x i ≤ mass (w i) m)
    (capacity : ∀ j, j < m → mass (fun i => w i j) n ≤ v*y j) :
    u * mass x n ≤ v * mass y m := by
  calc
    _ = mass (fun i => u*x i) n := (mass_scale x u n).symm
    _ ≤ mass (fun i => mass (w i) m) n := mass_mono _ _ n supply
    _ = mass (fun j => mass (fun i => w i j) n) m := exchange w n m
    _ ≤ mass (fun j => v*y j) m := mass_mono _ _ m capacity
    _ = _ := mass_scale y v m

/-- The same extra share can be sent along two ordinary reallocations and
one new far incidence without increasing either intermediate parent. -/
theorem exchange_three (a b c t : Nat) (hc : t ≤ c) (hb : t ≤ b) :
    (a+t)+(b-t)=a+b ∧ (b+t)+(c-t)=b+c := by omega

private def suffixes : List (List Nat) :=
  [[0, 1],
   [2],
   [3, 4],
   [5, 6],
   [7],
   [0, 1],
   [2],
   [3, 4]]
private def prefixes : List (List Nat) :=
  [[0, 5],
   [0, 5],
   [1, 6],
   [2, 7],
   [2, 7],
   [3],
   [3],
   [4]]

private def sectorMatrix : List (List Int) :=
  [[158, 998, 1597, -29, 33, 542, 1489, -70],
   [-146, 1302, 1597, -1727, 1731, 556, 1475, -70],
   [-312, 1497, 1568, -1042, 1046, -3034, 1669, 3326],
   [1597, -1593, 1957, 722, 74, 1597, -1593, 1957],
   [776, -772, 1957, 3326, -2530, 776, -772, 1957],
   [998, 599, -1593, 2060, -103, 614, 108, 74],
   [1331, 266, -1593, 362, 1595, 629, 93, 74],
   [316, 460, -772, 1046, 911, 3038, 288, -2530]]
private def sphereMatrix : List (List Int) :=
  [[-1976, -845, -197, -2563, 1176, -1793, 62, -1494],
   [-2006, -815, -197, -2526, 1139, -3297, 1566, -1494],
   [-2006, 1039, -2051, -2395, 1008, -3297, 1779, -1707],
   [-197, -1190, -1838, -1287, 107, -197, -1190, -1838],
   [-2258, 871, -1838, -1707, 527, -2258, 871, -1838],
   [-845, 648, -1190, 832, -2670, -1028, -259, 107],
   [1039, -1236, -1190, 1008, -2846, 2330, -3617, 107],
   [619, -2877, 871, 1008, -2846, 1910, -3617, 527]]

private def entry (matrix : List (List Int)) (i j : Nat) : Int :=
  (((matrix[i]?).getD [])[j]?).getD 0

private def exported (matrix : List (List Int)) (p t : Nat) : Int :=
  (((suffixes[t]?).getD []).map (fun b => entry matrix p b)).sum

private def imported (matrix : List (List Int)) (p t : Nat) : Int :=
  (((prefixes[p]?).getD []).map (fun a => entry matrix a t)).sum

set_option maxHeartbeats 2000000 in
theorem signed_sector_contexts : ∀ p t : Fin 8,
    exported sectorMatrix p.val t.val = imported sectorMatrix p.val t.val := by decide

set_option maxHeartbeats 2000000 in
theorem signed_sphere_contexts : ∀ p t : Fin 8,
    exported sphereMatrix p.val t.val = imported sphereMatrix p.val t.val := by decide

theorem axis_corrections :
    entry sectorMatrix 5 0=entry sectorMatrix 0 1 ∧
    entry sphereMatrix 5 0=entry sphereMatrix 0 1 := by decide

end MO515077.SignedPhysicalTransport
#print axioms MO515077.SignedPhysicalTransport.mass_mono
#print axioms MO515077.SignedPhysicalTransport.exchange
#print axioms MO515077.SignedPhysicalTransport.physical_hall
#print axioms MO515077.SignedPhysicalTransport.exchange_three
#print axioms MO515077.SignedPhysicalTransport.signed_sector_contexts
#print axioms MO515077.SignedPhysicalTransport.signed_sphere_contexts
#print axioms MO515077.SignedPhysicalTransport.axis_corrections
