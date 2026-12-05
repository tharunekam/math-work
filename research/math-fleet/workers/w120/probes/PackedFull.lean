import Init
namespace OMA.A093811Packed

def periodicQ (bits stride length : Nat) : Nat :=
  ((1 <<< (bits * stride * length)) - 1) / ((1 <<< (bits * stride)) - 1)

def tailRow (bits R N d coefficient : Nat) : Nat :=
  if R < N/d then
    coefficient * ((periodicQ bits d (N/d-R)) <<< (bits*d*(R+1)))
  else 0

def clipWord (bits cap a : Nat) : Nat :=
  a &&& ((1 <<< (bits*(cap+1))) - 1)

private def shiftWord (bits cap e a : Nat) : Nat :=
  if e ≤ cap then clipWord bits cap (a <<< (bits*e)) else 0

private def placeTerms (bits cap stride a : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => placeTerms bits cap stride a j + j * shiftWord bits cap (stride*j) a

def evalDigits (bits cap : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, q => clipWord bits cap (placeTerms bits cap q (1+evalDigits bits cap k (q*10)) 10)

private def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else n % 10 * digitP fuel (n / 10)

def packedRows (bits cap R : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => packedRows bits cap R k +
      (evalDigits bits cap 5 (k+1) + tailRow bits R cap (k+1) (digitP 5 (k+1)))

def closedMask : Nat :=
  let ones := periodicQ 40 1 99998
  let packed := clipWord 40 99997 (packedRows 40 99997 316 316)
  (packed + (2^39-78735)*ones) &&& (2^39*ones)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
#time example : closedMask = 0 := by decide +kernel
end OMA.A093811Packed
