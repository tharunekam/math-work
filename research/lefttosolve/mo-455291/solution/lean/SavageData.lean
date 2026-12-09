import SavageStatement

/- Finite data for the 41 × 12 cycle.  Mask bit 41*y+x denotes point (x,y).
   Generated from solution/verify.py by solution/generate_lean.py. -/
namespace OMA.S_mo_455291.Cert

abbrev BoardPoint := Point 41 12
abbrev BoardSet := Stones 41 12
abbrev BoardPos := Position 41 12

def pointIndex (p : BoardPoint) : Nat := p.2.val * 41 + p.1.val

def boardSet (mask : Nat) : BoardSet :=
  Finset.univ.filter fun p => mask.testBit (pointIndex p) = true

@[simp] theorem mem_boardSet (p : BoardPoint) (mask : Nat) :
    p ∈ boardSet mask ↔ mask.testBit (pointIndex p) = true := by
  simp [boardSet]

def boardPosition (black white : Nat) (turn : Bool) (allowance : Nat) : BoardPos :=
  ⟨boardSet black, boardSet white, turn, allowance⟩

def seedBlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02880ae3ff01fc07d02a80aa02a81fc07f01fc0
def seedBlack : BoardSet := boardSet seedBlackBits
def seedWhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc47f01800fe03f82fc07d01f407e03f80fe03f
def seedWhite : BoardSet := boardSet seedWhiteBits
def seed : BoardPos :=
  ⟨seedBlack, seedWhite, true, 1⟩

def entryBlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def entryBlack : BoardSet := boardSet entryBlackBits
def entryWhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc07d01f407e03f80fe03f
def entryWhite : BoardSet := boardSet entryWhiteBits
def entry : BoardPos :=
  ⟨entryBlack, entryWhite, false, 2⟩

def openingMoveBits : Nat := 0x2000000000000000000000000000000000000
def openingMove : BoardSet := boardSet openingMoveBits
def openingGoneBits : Nat := 0x4000000000000000000000000000000000000
def openingGone : BoardSet := boardSet openingGoneBits

def phase0BlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def phase0Black : BoardSet := boardSet phase0BlackBits
def phase0WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc07d01f407e03f80fe03f
def phase0White : BoardSet := boardSet phase0WhiteBits
def phase0 : BoardPos :=
  ⟨phase0Black, phase0White, false, 5⟩

def move0Bits : Nat := 0x40000000000000000000000000000000000000000040000000000000000000000000000000
def move0 : BoardSet := boardSet move0Bits
def gone0Bits : Nat := 0x1f800000000fc000000007e00000000bf000000001f800000000fc000000003e000000001f00000000038000000000000000000000000000000
def gone0 : BoardSet := boardSet gone0Bits

def phase1BlackBits : Nat := 0x1fc07f00000fe03f8000055015400003f80fe000015405500000fe03f8003f80fe03f81fc07f01f40aa02a80ae07f01fc07d02a80aa02a81fc07f01fc0
def phase1Black : BoardSet := boardSet phase1BlackBits
def phase1WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f
def phase1White : BoardSet := boardSet phase1WhiteBits
def phase1 : BoardPos :=
  ⟨phase1Black, phase1White, true, 51⟩

def move1Bits : Nat := 0x1f800000000fc02a00a807e00000000a004a0128010000000000800000000000000000008054015005000000000000140250094000000000000
def move1 : BoardSet := boardSet move1Bits
def gone1Bits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc00003f80fe00001fc07f00000fe03f800007d01f400003f80fe000
def gone1 : BoardSet := boardSet gone1Bits

def phase2BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a005f417d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e82fa0be81fc07f01fc0
def phase2Black : BoardSet := boardSet phase2BlackBits
def phase2WhiteBits : Nat := 0x400000000020000000001c000000002fc000000007e000000003f
def phase2White : BoardSet := boardSet phase2WhiteBits
def phase2 : BoardPos :=
  ⟨phase2Black, phase2White, false, 206⟩

def move2Bits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc03e03f80fe01f015405500380fe03f8000055015400003f80fe000
def move2 : BoardSet := boardSet move2Bits
def gone2Bits : Nat := 0x400100000000000000000000000000000000000000000000000000000000000200080000000000000
def gone2 : BoardSet := boardSet gone2Bits

def phase3BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a001f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03e81fc07f01fc0
def phase3Black : BoardSet := boardSet phase3BlackBits
def phase3WhiteBits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc07e03f80fe03f015405501f80fe03f82fc055015407e03f80fe03f
def phase3White : BoardSet := boardSet phase3WhiteBits
def phase3 : BoardPos :=
  ⟨phase3Black, phase3White, true, 5⟩

def move3Bits : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000001000000000000
def move3 : BoardSet := boardSet move3Bits
def gone3Bits : Nat := 0x1e000000000f8000000007c000000007e000000003f000000001f800000002fc000000007e000000003f
def gone3 : BoardSet := boardSet gone3Bits

def phase4BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a101f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0
def phase4Black : BoardSet := boardSet phase4BlackBits
def phase4WhiteBits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f40aa02a80aa07f01fc07f0007f01fc00003f80fe000015405500000fe03f8000055015400003f80fe000
def phase4White : BoardSet := boardSet phase4WhiteBits
def phase4 : BoardPos :=
  ⟨phase4Black, phase4White, false, 52⟩

def move4Bits : Nat := 0x201500540140000000000005009402500000000000000000000040000000002000a802a018000000002fc12804a007e000000003f
def move4 : BoardSet := boardSet move4Bits
def gone4Bits : Nat := 0x1fc07f00000fe03f800007f01fc00003f80fe00001f407d00000fe03f8003f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0
def gone4 : BoardSet := boardSet gone4Bits

def phase5BlackBits : Nat := 0x1f800000000fc000000007e00000000a10000000010000000000800000000000000000000000000000000000000000000000000000000000000
def phase5Black : BoardSet := boardSet phase5BlackBits
def phase5WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa0be82fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc17d05f407e03f80fe03f
def phase5White : BoardSet := boardSet phase5WhiteBits
def phase5 : BoardPos :=
  ⟨phase5Black, phase5White, true, 206⟩

def move5Bits : Nat := 0x1fc07f00000fe03f8000055015400003f80fe01e015405500f80fe03f807ff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def move5 : BoardSet := boardSet move5Bits
def gone5Bits : Nat := 0x8002000000000000000000000000000000000000000000000000000000010004000000000000000
def gone5 : BoardSet := boardSet gone5Bits

end OMA.S_mo_455291.Cert
