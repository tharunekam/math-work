prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace W247.Exterior2

def sectionDirections : List Nat := [1, 17, 26, 27, 28, 35, 40, 46, 48, 52, 54, 56, 59]
def secants : List (List Nat) := [
  [1, 2, 15, 28, 41, 54],
  [1, 4, 17, 30, 43, 56],
  [1, 7, 20, 33, 46, 59],
  [1, 9, 22, 35, 48, 61],
  [1, 13, 26, 39, 52, 65],
  [1, 14, 27, 40, 53, 66],
  [3, 11, 46, 48, 52, 64],
  [4, 23, 40, 48, 54, 63],
  [5, 12, 34, 54, 56, 59],
  [8, 10, 28, 35, 40, 50],
  [8, 27, 31, 52, 54, 58],
  [11, 26, 32, 35, 49, 56],
  [12, 17, 40, 45, 46, 55],
  [13, 18, 28, 46, 47, 56],
  [14, 16, 35, 38, 52, 59],
  [15, 27, 45, 48, 56, 62],
  [16, 26, 28, 37, 48, 53],
  [17, 18, 48, 51, 59, 65],
  [17, 20, 28, 32, 44, 52],
  [17, 21, 35, 37, 54, 66],
  [23, 27, 28, 30, 59, 60],
  [24, 27, 35, 39, 46, 51],
  [25, 26, 43, 46, 54, 60],
  [17, 26, 27, 29, 38, 41],
  [26, 36, 40, 44, 47, 59],
  [21, 22, 40, 42, 52, 56]
]
def exterior : List (List Nat) := [
  [2, 10, 45, 47, 51, 63],
  [2, 11, 14, 18, 23, 25],
  [3, 22, 39, 47, 62, 66],
  [4, 7, 8, 16, 18, 24],
  [4, 11, 33, 55, 58, 66],
  [4, 12, 47, 49, 53, 65],
  [4, 22, 32, 50, 51, 60],
  [5, 7, 32, 37, 38, 47],
  [5, 20, 29, 39, 43, 63],
  [8, 11, 12, 15, 20, 22],
  [8, 13, 43, 45, 49, 61],
  [9, 12, 13, 16, 21, 23],
  [10, 15, 38, 43, 44, 66],
  [11, 13, 30, 31, 38, 53],
  [12, 14, 31, 32, 39, 41],
  [13, 15, 34, 37, 51, 58],
  [14, 20, 37, 45, 60, 64],
  [15, 18, 30, 39, 42, 50],
  [18, 21, 29, 33, 45, 53],
  [20, 21, 41, 51, 55, 62],
  [16, 41, 42, 44, 60, 61],
  [23, 24, 37, 41, 43, 65],
  [16, 25, 30, 32, 36, 66],
  [3, 9, 14, 30, 44, 65],
  [8, 21, 36, 38, 60, 65],
  [22, 23, 34, 44, 53, 64]
]

def mask (r : List Nat) : Nat := r.foldl (fun m a => m ||| (1 <<< a)) 0

def pairCheck : List Nat → Bool
  | [] => true
  | m::ms => ms.all (fun n => let v := m &&& n; v &&& (v-1) == 0) && pairCheck ms

def goodRow (r : List Nat) : Bool := r.length == 6 && decide r.Nodup && r.all (fun x => 0 < x && x ≤ 66)

def degree (r : List (List Nat)) (x : Nat) : Nat := (r.filter (fun v => v.contains x)).length

theorem directionBounds : sectionDirections.length = 13 ∧ sectionDirections.Nodup ∧ secants.length = 26 ∧ exterior.length = 26 ∧
    (secants ++ exterior).all goodRow = true := by decide +kernel

theorem pairUniqueness : pairCheck ((secants ++ exterior).map mask) = true := by decide +kernel

theorem sectionCoverage :
    secants.all (fun b => (b.filter (fun x => sectionDirections.contains x)).length == 3) = true ∧
    exterior.all (fun b => b.all (fun x => !(sectionDirections.contains x))) = true ∧
    sectionDirections.all (fun a => sectionDirections.all (fun b => a == b || secants.any (fun r => r.contains a && r.contains b))) = true := by decide +kernel

theorem exteriorDegrees :
    (List.range 67).all (fun x => x == 0 || sectionDirections.contains x || degree exterior x == 2 * degree secants x) = true := by decide +kernel

#print axioms directionBounds
#print axioms pairUniqueness
#print axioms sectionCoverage
#print axioms exteriorDegrees
end W247.Exterior2
