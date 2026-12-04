import Green14Search
import RankPicker

namespace RankPilot1

def stream : Green14Rank.RankState := ⟨[], 0x1, 1, 21⟩

theorem checked :
    (Green14Search.visit Green14Rank.pick 218 48 stream
      0x00000000020000000000000000c0084020011220000088000080000000000000
      0x0000000000200aaf5106afcb9b2fe59bcffae9decd2d7696b81a244a02010aa5).map Green14Rank.RankState.position = some 22 := by
  decide +kernel

end RankPilot1
