import WordPilot
import WordReachSound
namespace FourTermInterval.DensitySweep

theorem wordRanks {s : Nat → Bool} (free : Free s 90) : ReachSound Word.canReach s :=
  fun available need xs nd inside enough =>
    Word.canReach_sound available need free xs nd inside enough

theorem verifiedWord21 {s : Nat → Bool} (free : Free s 90) (known : KnownWord s 25100172791067) :
    count s 45 45 ≤ 19 := rejectWord_sound free Word.canReach (wordRanks free) _ _ known wordBranch21

#print axioms verifiedWord21
end FourTermInterval.DensitySweep
