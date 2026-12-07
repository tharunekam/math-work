module

public import W51PhaseTransfer

@[expose] public section
namespace W51.PhaseTransfer
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs (strip)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (drive)

set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16000

private def read24 (i : Nat) : Nat :=
  (0x3ade1552362b3c2e00c3e0d458a89e170098ded9c15ccf0b85bcac28e7fb2785c0184dfd9464b3c2e02dedd514b989e17071e0447aaa4cf0b86d92114dc2f2785c388809f2f26b3c2e014d02d8c9089e1700897fa20f6ccf0b8027ec2334d32785c1e9a5fd37e8b3c2e128a9d3d1c789e1701463e509d74cf0b8034f04e8f172785c09795898de2b3c2e01a795b0b4a89e17020388d20b5ccf0b844083d1f4fb2785c0d8f92b1ce4b3c2e07b01ed0b7989e17056a6b40a4a4cf0b836293aeed2f2785c019eef02da6b3c2e0bf269a565089e1702b14481c56ccf0b819d4eb39fd32785c019b692ae68b3c2e0a24c9a990789e1702e76c5b7374cf0b8658b0290a172785c1e55fc98962b3c2e15105ede88a89e170e9957a1295ccf0b85ef9b7e6bfb2785c2bc3c5d2a64b3c2e1091d5805b989e170f5b8c8702a4cf0b869a4e91a82f2785c19f07764d26b3c2e0d5f6ce5b9089e1705f14378e76ccf0b857d98c240d32785c205b30d29e8b3c2e05697cd1ac789e17036302f5c574cf0b86a6a8a563172785c1d209885fe2b3c2e18a9af42e4a89e1703eacd3f735ccf0b83c451b680fb2785c1f17e26aee4b3c2e0794055b27989e1707d5af78fca4cf0b87e95d7c192f2785c2fe9b614ba6b3c2e111536e4d5089e1708e09679fd6ccf0b814b82f683d32785c213b493c868b3c2e05e0dc00c0789e170581f0128b74cf0b82d3906b7e172785c161865ad362b3c2e0a918b48d8a89e170 >>> (65*i)) % 2^65

private theorem step24 : ∀ i : Fin 65,
    drive 63 1792 0 (read24 i.val) = read24 (i.val+1) := by decide +kernel

theorem return24 (aux : Nat) (h : strip aux 63 4128768=12184687311858557296) :
    strip aux 63 4245248=33934810734959124848 := by
  have start : strip aux 63 4128768=read24 0 := h.trans (by decide +kernel)
  have endState := checked_chain 63 1792 65 4128768 aux read24
    (by decide) (by decide) start step24
  exact endState.trans (by decide +kernel)

#print axioms return24
end W51.PhaseTransfer
