import Repeated41TailPratt
import Repeated41Tail1913Cover

namespace Repeated41Tail1913Data
open Repeated41TailRows Repeated41TailPratt

/-- Distinct vertices appearing in the 31 explicit obstruction certificates. -/
def numbers : List Nat := [11, 17, 19, 23, 29, 31, 79, 277, 491, 1553, 1931, 2039, 2267, 2531, 4481, 4957, 6317, 7013, 7109, 8539, 11299, 12809, 12953, 13577, 14489, 16063, 19309, 20389, 22159, 22669, 26513, 27953, 44809, 44953, 45337, 45557, 55117, 96377, 132953, 153701, 691241, 903919, 1329529, 1807837, 33584561, 38180969, 94831441, 189662881, 14170964957, 16733127737, 23233706849, 108020109149, 136992911173, 250739578049, 409199473997]

/-- These binary roots lead to an excluded ordinary prime at or below 18128. -/
def chains : List (Nat × List Nat) := [
  (1531, [55117, 31]),
  (1537, [153701, 8539]),
  (1571, [691241, 23]),
  (1579, [6317]),
  (1601, [12809]),
  (1609, [19309, 1931]),
  (1619, [12953]),
  (1627, [45557, 2531]),
  (1657, [26513, 491]),
  (1697, [13577]),
  (1699, [20389, 2039]),
  (1721, [96377, 16063]),
  (1747, [27953, 1553]),
  (1753, [7013]),
  (1777, [7109]),
  (1787, [1329529, 132953, 22159, 277]),
  (1811, [14489]),
  (1867, [44809, 4481]),
  (1873, [44953, 19]),
  (1889, [45337, 22669, 2267]),
  (1907, [1807837, 903919, 11299]),
  (1523, [108020109149, 29]),
  (1801, [23233706849, 4957]),
  (2113, [189662881, 94831441, 79]),
  (2131, [33584561, 11]),
  (2161, [14170964957, 17]),
  (2179, [409199473997, 17])]

/-- These binary roots would supply 3 or 7 a second time. -/
def collisions : List (Nat × Nat) := [
  (1553, 16733127737),
  (1667, 38180969),
  (1723, 136992911173),
  (2003, 250739578049)]

def collisionB (r : Nat × Nat) : Bool :=
  decide (r.2 ∈ numbers ∧ r.2 ∉ anchors ∧ r.2 ∣ 4^r.1+1 ∧
    (3 ∣ r.2+1 ∨ 7 ∣ r.2+1))

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

theorem chains_checked : chains.all (rowB' numbers) = true := by decide +kernel

theorem collisions_checked : collisions.all collisionB = true := by decide +kernel

theorem represented : Repeated41Tail1913Cover.exponents.all (fun e =>
    chains.any (fun r => decide (r.1=e)) || collisions.any (fun r => decide (r.1=e))) = true := by
  decide +kernel

end Repeated41Tail1913Data
