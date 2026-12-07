import Std

namespace Fleet107PlanarWitness

abbrev Point := Fin 14

def height (a : Point) : Int :=
  ([0,3,5,6,26,28,29,34,35,37,108,109,111,114] : List Int).getD a.val 0

def turn (a b c : Point) : Int :=
  ((b.val : Int) - a.val) * (height c - height a) -
  ((c.val : Int) - a.val) * (height b - height a)

def sign (a b c : Point) : Bool := decide (0 < turn a b c)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem general_position :
    ∀ a b : Point, a < b → ∀ c : Point, b < c → turn a b c ≠ 0 := by
  decide +kernel

def noFiveAt (a : Point) : Prop :=
  ∀ b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d →
    ∀ e : Point, d < e → ¬ (sign a b c = sign b c d ∧ sign b c d = sign c d e)

def four (s : Bool) (a d : Point) : Prop :=
  ∃ b : Point, a < b ∧ ∃ c : Point,
    b < c ∧ c < d ∧ sign a b c = s ∧ sign b c d = s

def separatedAt (a : Point) : Prop :=
  ∀ d : Point, ¬ (four true a d ∧ four false a d)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_0 : noFiveAt 0 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_1 : noFiveAt 1 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_2 : noFiveAt 2 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_3 : noFiveAt 3 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_4 : noFiveAt 4 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_5 : noFiveAt 5 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_6 : noFiveAt 6 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_7 : noFiveAt 7 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_8 : noFiveAt 8 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_9 : noFiveAt 9 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_10 : noFiveAt 10 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_11 : noFiveAt 11 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_12 : noFiveAt 12 := by
  unfold noFiveAt
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_five_13 : noFiveAt 13 := by
  unfold noFiveAt
  decide +kernel

theorem no_five : ∀ a : Point, noFiveAt a := by
  rintro ⟨n,hn⟩
  match n with
  | 0 => exact no_five_0
  | 1 => exact no_five_1
  | 2 => exact no_five_2
  | 3 => exact no_five_3
  | 4 => exact no_five_4
  | 5 => exact no_five_5
  | 6 => exact no_five_6
  | 7 => exact no_five_7
  | 8 => exact no_five_8
  | 9 => exact no_five_9
  | 10 => exact no_five_10
  | 11 => exact no_five_11
  | 12 => exact no_five_12
  | 13 => exact no_five_13
  | n+14 => omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_0 : separatedAt 0 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_1 : separatedAt 1 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_2 : separatedAt 2 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_3 : separatedAt 3 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_4 : separatedAt 4 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_5 : separatedAt 5 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_6 : separatedAt 6 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_7 : separatedAt 7 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_8 : separatedAt 8 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_9 : separatedAt 9 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_10 : separatedAt 10 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_11 : separatedAt 11 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_12 : separatedAt 12 := by
  unfold separatedAt four
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem no_common_endpoints_13 : separatedAt 13 := by
  unfold separatedAt four
  decide +kernel

theorem no_common_endpoints : ∀ a : Point, separatedAt a := by
  rintro ⟨n,hn⟩
  match n with
  | 0 => exact no_common_endpoints_0
  | 1 => exact no_common_endpoints_1
  | 2 => exact no_common_endpoints_2
  | 3 => exact no_common_endpoints_3
  | 4 => exact no_common_endpoints_4
  | 5 => exact no_common_endpoints_5
  | 6 => exact no_common_endpoints_6
  | 7 => exact no_common_endpoints_7
  | 8 => exact no_common_endpoints_8
  | 9 => exact no_common_endpoints_9
  | 10 => exact no_common_endpoints_10
  | 11 => exact no_common_endpoints_11
  | 12 => exact no_common_endpoints_12
  | 13 => exact no_common_endpoints_13
  | n+14 => omega

#print axioms general_position
#print axioms no_five
#print axioms no_common_endpoints

end Fleet107PlanarWitness
