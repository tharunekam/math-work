prelude
import Masks7
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G7
def r56 : List (List Nat) := unpack 36 0x2c42612c41572c40642c3f782c3c442c3b5c2c383e2c37822c32582c314a2c2e722c2d6a2b7c832b72802b6c6d2b6a7f2b686f2b66772b63652b5f792b5d7b2b5a812b58622b56712b54672b525b2b50532b4e842b4b6b2b4a612b486e2b467a2b45602b43512b42572b4078
theorem ok56 : Good r56 m56 m57 36 := by
  constructor <;> decide +kernel
def r57 : List (List Nat) := unpack 36 0x2d56802d545d2d52732d507d2d4d6d2d4a702d48622d477b2d45532d427a2d3f5b2d3e5e2d3c762d3a842d37772d363b2d35382d30572d2f512c7b832c6b6d2c69802c67702c65772c59812c567f2c55712c536f2c515b2c50542c4e5e2c4d842c49622c484c2c476e2c465f
theorem ok57 : Good r57 m57 m58 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G7
