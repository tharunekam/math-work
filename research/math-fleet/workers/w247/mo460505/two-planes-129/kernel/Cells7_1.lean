prelude
import Masks7
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G7
def r52 : List (List Nat) := unpack 36 0x2c32542c31522c2e5e2c2d4a2b7c7d2b72782b70832b6c752b696b2b686d2b65672b62772b5e822b596f2b58762b56632b54742b52732b4f7b2b4e842b4b552b4a812b487f2b47802b46602b45792b44532b425d2b405c2b3e6e2b3c712b3a7e2b38642b34612b333b2b3251
theorem ok52 : Good r52 m52 m53 36 := by
  constructor <;> decide +kernel
def r53 : List (List Nat) := unpack 36 0x2d36632d353d2d34532d33452d304b2d2f432c7b7d2c6f832c6b752c676d2c61782c5c7f2c5b802c586a2c57762c55632c51742c4e5a2c4d842c49822c45602c44732c43532c42812c415d2c40472c3e662c3d6e2c3c772c3b712c3a502c397e2c384c2c37642c34722c3362
theorem ok53 : Good r53 m53 m54 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G7
