import Physical26Shard0
import Physical26Shard1
import Physical26Shard2
import Physical26Shard3
import Physical26Shard4
import Physical26Shard5
import Physical26Shard6
import Physical26Shard7
namespace MathFleet.W104.Degree26
open MathFleet.W104.Degree26Chart OMA.S_oeis_a401119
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

theorem readKey_sound (k : ℕ) (hk : k<39573) : 6≤diffUnif 26 (readKey k) := by
  have hs : k%8<8 := Nat.mod_lt _ (by decide)
  have hlen : k/8<shardSize (k%8) := by
    unfold shardSize
    split <;> omega
  have hg : k/8/32<155 := by omega
  have hj : (k/8)%32 < groupLen (k%8) (k/8/32) := by
    unfold groupLen
    apply lt_min (Nat.mod_lt _ (by decide))
    omega
  have h := all_shards_sound (k%8) hs (k/8/32) hg ((k/8)%32) hj
  have he : 8*(32*(k/8/32)+(k/8)%32)+k%8=k := by omega
  simpa only [he] using h

theorem negativeKey_sound (i : ℕ) : 6≤diffUnif 26 (keyAt i) :=
  readKey_sound (i%39573) (Nat.mod_lt _ (by decide))
#print axioms negativeKey_sound
end MathFleet.W104.Degree26
