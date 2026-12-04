import Green14Search
import RankPicker

namespace RankPilot308

def stream : Green14Rank.RankState := ⟨[], 0x77b0aa29f1ba36981f86d6519253e4f7ee956af4cfd37e28cc53ddcb302499f024a3835b7848275cf3c3c6a1e, 355, 560⟩

theorem checked :
    (Green14Search.visit Green14Rank.pick 218 48 stream
      0x0000000002000000000000000000080000011220000008000080000000000000
      0x00000000000008000006264288aca1808d98e9c6c521e082a002244800000aa4).map Green14Rank.RankState.position = some 915 := by
  decide +kernel

end RankPilot308
