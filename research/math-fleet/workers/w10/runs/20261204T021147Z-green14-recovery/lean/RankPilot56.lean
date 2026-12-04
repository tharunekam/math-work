import Green14Search
import RankPicker

namespace RankPilot56

def stream : Green14Rank.RankState := ⟨[], 0x59f76dd9713466db, 63, 49⟩

theorem checked :
    (Green14Search.visit Green14Rank.pick 218 48 stream
      0x0000000002000000000000040080080000011220000008000080000000000000
      0x0000000000000a244106264a882e21c1cd9ae9c6d5216282a80a244800000aa4).map Green14Rank.RankState.position = some 112 := by
  decide +kernel

end RankPilot56
