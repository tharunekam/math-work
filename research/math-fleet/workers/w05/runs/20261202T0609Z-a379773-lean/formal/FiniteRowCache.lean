import FiniteCache
import BankCache

namespace A379773.FiniteBox

def cachedFrame (caps : List ℕ) : Frame where
  p := shortPrimes[caps.length-1]!
  cap := caps.headD 0
  highValue := FiniteBank.cachedValueFrom 0 caps.reverse
  primeProduct := FiniteBank.cachedValueFrom 0 (List.replicate caps.length 1)
  upperA := caps.prod
  upperB := shrink caps
  upperC := H caps

def cachedPacked : List ℕ → List Frame
  | [] => []
  | c::cs => cachedFrame (c::cs)::cachedPacked cs

theorem frame_eq_cached (cs : List ℕ) (hs : cs.length ≤ 16) : frame cs = cachedFrame cs := by
  unfold frame cachedFrame value
  rw [short_prime_table (cs.length-1) (by omega),
    FiniteBank.valueFrom_cached 0 cs.reverse (by simp; omega),
    FiniteBank.valueFrom_cached 0 (List.replicate cs.length 1) (by simp; omega)]

theorem packed_eq_cached (cs : List ℕ) (hs : cs.length ≤ 16) :
    packed cs = cachedPacked cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hl : cs.length ≤ 16 := by simp only [List.length_cons] at hs; omega
    simp only [packed,cachedPacked,frame_eq_cached _ hs,ih hl]

end A379773.FiniteBox
