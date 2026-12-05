import Physical28Shard0
import Physical28Shard1
import Physical28Shard2
import Physical28Shard3
import Physical28Shard4
import Physical28Shard5
import Physical28Shard6
import Physical28Shard7
namespace MathFleet.W104.Degree28
open MathFleet.W104.Degree28Chart OMA.S_oeis_a401119
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

theorem all_shards_sound : ∀ s, s<8 → shardSound s
  | 0, _ => shard0_sound
  | 1, _ => shard1_sound
  | 2, _ => shard2_sound
  | 3, _ => shard3_sound
  | 4, _ => shard4_sound
  | 5, _ => shard5_sound
  | 6, _ => shard6_sound
  | 7, _ => shard7_sound
  | s+8, h => by omega

theorem readKey_sound (k : ℕ) (hk : k<20384) : 6≤diffUnif 28 (readKey k) := by
  have hs : k%8<8 := Nat.mod_lt _ (by decide)
  have hlen : k/8<shardSize (k%8) := by
    unfold shardSize
    omega
  have hg : k/8/32<80 := by omega
  have hj : (k/8)%32 < groupLen (k%8) (k/8/32) := by
    unfold groupLen
    apply lt_min (Nat.mod_lt _ (by decide))
    omega
  have h := all_shards_sound (k%8) hs (k/8/32) hg ((k/8)%32) hj
  have he : 8*(32*(k/8/32)+(k/8)%32)+k%8=k := by omega
  simpa only [he] using h

theorem negativeKey_sound (i : ℕ) : 6≤diffUnif 28 (keyAt i) :=
  readKey_sound (i%20384) (Nat.mod_lt _ (by decide))
#print axioms negativeKey_sound
end MathFleet.W104.Degree28
