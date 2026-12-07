import RootTables

namespace W402.RootProbe
open W402.RootTables

def byte (word : Nat → Nat) (position : Nat) : Nat :=
  (word (position / 1024) >>> (8 * (position % 1024))) &&& 255

def varint (word : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, position =>
      let digit := byte word position
      if digit < 128 then some (digit, position + 1)
      else (varint word fuel (position + 1)).map fun next =>
        (digit % 128 + 128 * next.1, next.2)

def field (words : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field words start n + (byte words (start+n) <<< (8*n))

def bitsAt (words : Nat → Nat) (position width : Nat) : Nat :=
  let limb := position / 8192
  let offset := position % 8192
  let low := words limb >>> offset
  let value := if offset + width ≤ 8192 then low else low ||| (words (limb+1) <<< (8192-offset))
  value &&& ((1 <<< width)-1)

def oldHeader (unit : Nat) := field units (6*unit) 6
def fastHeader (unit : Nat) := bitsAt units (48*unit) 48
def headersAgree (unit : Nat) := oldHeader unit == fastHeader unit

def scan (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count+1 => f start && scan f (start+1) count

def Covered (f : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → f i = true

theorem scan_sound (f : Nat → Bool) (start count : Nat) (ok : scan f start count = true) :
    Covered f start (start+count) := by
  induction count generalizing start with
  | zero =>
    intro i lower upper
    omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    intro i lower upper
    by_cases same : i = start
    · simpa only [same] using both.1
    · exact ih (start+1) both.2 i (by omega) (by omega)

theorem join {f : Nat → Bool} {start middle stop : Nat}
    (left : Covered f start middle) (right : Covered f middle stop) : Covered f start stop := by
  intro i lower upper
  by_cases side : i < middle
  · exact left i lower side
  · exact right i (by omega) upper

end W402.RootProbe
