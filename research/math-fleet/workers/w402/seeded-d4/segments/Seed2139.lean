import OrientedMemo
import MemoSegments
import CloseWhen
import NegativeCheck

/-! Complete finite rooted certificate for marked diagram 2139. -/
namespace W402.Seeded.Diagram2139
open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof

def root : Board := ⟨13, 0x1000010000004000080000400000a000902000a040100a0002500040900014000024⟩

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 3), (7, 5), (8, 6), (9, 5), (10, 2), (11, 6), (12, 4)]

def pivotWord (index : Nat) : Nat :=
  if index = 0 then 0x0e37b596cba5b2b020c85946424ea4d24ea493994d244aa97089368a26011017241a68090990db6454491531b65b1247c8c36de040254a9b75b72830976db5d0f3db6b819d32084574bf48819004926441694105b5c6c8b6882c56d7080072489802db58052b6eb75b5cb0c2a64941228a8401498092540920136d46db75badb70474b2dba924f5758c342e152b18747b948b81701949acc31d0da0e925920b8c40d5b77328886da100114e15da2dc5b921d276925b00a4b32a3b154516ed6bdb66d8804d921940232db8b46bbd562bec88e0c879dc2ad6947040dd640185546db9248cb20aa1b41bced0315702b2b1536fcdb3f2b8a05dc3f29d6dc99fddf80195a805259db695c61911dfd34d6c076df6c3e95ada61f6f5d56db580fb93369265fbc7f24d977787308 else 0

def noReference (_ : Nat) : Nat := 0x7fffff0000

def includeLong (position : Nat) : Bool :=
  (0x1f4df1ff9b01880ffc61f3a783ff802ffe8faf1b38c02edc642ac801100002203d07058001017f1c74343f241b4068a8e4209092000f68300000632009018000100000d03432482f0c3fd2f9ffefcc8b1c48ba14120008230e10068c4473f010cc3807000 : Nat).testBit position

def base : Program Board (Nat → Nat) :=
  {W402.OrientedMemo.orientedProgram (fun _ => false) includeLong pivotWord noReference with
    embeds := fun _ _ _ => false}

namespace Segments

def segmentProgram : Program Board (Nat → Nat) :=
  base.closeWhen W402.Seeded.Negative2467.contains

def board4 : Board := ⟨20, 0x10000040000800002000000800002000c020000010000100c0004030080000400080a000902000a040100a0002500040900014000024⟩
def board27 : Board := ⟨19, 0x40000800002400000800002000c02000001000010050004030080000400080a000902000a040100a0002500040900014000024⟩
def board32 : Board := ⟨19, 0x40000800002000000800006000c02000001000010044004030080000400080a000902000a040100a0002500040900014000024⟩
def board37 : Board := ⟨18, 0x800002400000800006000c02000001000010014004030080000400080a000902000a040100a0002500040900014000024⟩
def board41 : Board := ⟨19, 0x40000800002000000800002000c12000001000010042004030080000400080a000902000a040100a0002500040900014000024⟩
def board46 : Board := ⟨18, 0x800002400000800002000c12000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board54 : Board := ⟨18, 0x800002000000800006000c12000001000010006004030080000400080a000902000a040100a0002500040900014000024⟩
def board60 : Board := ⟨19, 0x40000800002000000800002000c02000001000010040204031080000400080a000902000a040100a0002500040900014000024⟩
def board67 : Board := ⟨18, 0x800002400000800002000c02000001000010010204031080000400080a000902000a040100a0002500040900014000024⟩
def board72 : Board := ⟨18, 0x800002000000800006000c02000001000010004204031080000400080a000902000a040100a0002500040900014000024⟩
def board79 : Board := ⟨19, 0x40000800002000000800002000c02000001000010040104030080004400080a000902000a040100a0002500040900014000024⟩
def board91 : Board := ⟨18, 0x800002400000800002000c02000001000010010104030080004400080a000902000a040100a0002500040900014000024⟩
def board96 : Board := ⟨18, 0x800002000000800006000c02000001000010004104030080004400080a000902000a040100a0002500040900014000024⟩
def board102 : Board := ⟨18, 0x800002000000800002000c02000001000010000304031080004400080a000902000a040100a0002500040900014000024⟩
def board112 : Board := ⟨19, 0x40000800002000000800002000c0200000100001004000c030080000400080a000902000a040100a0012500040900014000024⟩
def board117 : Board := ⟨18, 0x800002000000800006000c0200000100001000400c030080000400080a000902000a040100a0012500040900014000024⟩
def board121 : Board := ⟨18, 0x800002000000800002000c0200000100001000020c031080000400080a000902000a040100a0012500040900014000024⟩
def board126 : Board := ⟨18, 0x800002000000800002000c0200000100001000010c030080004400080a000902000a040100a0012500040900014000024⟩
def board3 : Board := ⟨18, 0x800002000000800002000c02000001000010000004030080000400080a000902000a040100a0002500040900014000024⟩
def board139 : Board := ⟨20, 0x800002000030100002000000800002000412000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board149 : Board := ⟨19, 0x2000010900002000000800002000c12000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board152 : Board := ⟨19, 0x2000010500002000000800002000412002001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board155 : Board := ⟨18, 0xd00002000000800002000c12002001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board161 : Board := ⟨19, 0x20000101800020000008000020004120000010000100220040b0080000400080a000902000a040100a0002500040900014000024⟩
def board138 : Board := ⟨18, 0x100002000000800002000412000001000010022004030080000400080a000902000a040100a0002500040900014000024⟩
def board169 : Board := ⟨18, 0x4000022400000800002000412000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board186 : Board := ⟨17, 0x3400000800002000412001001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board168 : Board := ⟨17, 0x2400000800002000412000001000010012004030080000400080a000902000a040100a0002500040900014000024⟩
def board206 : Board := ⟨17, 0x2000000800006000412000001000010006004030080000400080a000902000a040100a0002500040900014000024⟩
def board137 : Board := ⟨17, 0x2000000800002000412000001000010002004030080000400080a000902000a040100a0002500040900014000024⟩
def board219 : Board := ⟨19, 0x100000400002000000800002000406006001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board243 : Board := ⟨18, 0x400003000000800002000406003001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board250 : Board := ⟨18, 0x400002000000800002000406002021000010000004034080020400080a000902000a040100a0002500040900014000024⟩
def board258 : Board := ⟨17, 0x3000000800002000406001021000010000004034080020400080a000902000a040100a0002500040900014000024⟩
def board262 : Board := ⟨18, 0x400002000000800002000406002011000010000004030080030400080a000902000a040100a0002500040900014000024⟩
def board270 : Board := ⟨17, 0x2000000800002000406000031000010000004034080030400080a000902000a040100a0002500040900014000024⟩
def board218 : Board := ⟨17, 0x2000000800002000406000001000010000004030080020400080a000902000a040100a0002500040900014000024⟩
def board274 : Board := ⟨17, 0x2000000800002000402200001000010000004030080000400080a000902000a040100a0082500040900014000024⟩
def board290 : Board := ⟨16, 0x800002000006200001000010000004030080020400080a000902000a040100a0082500040900014000024⟩
def board2 : Board := ⟨16, 0x800002000002000001000010000004030080000400080a000902000a040100a0002500040900014000024⟩
def board312 : Board := ⟨19, 0x200000800004000010000182001802000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board325 : Board := ⟨18, 0x800004000010000182000812000021000010002004014080000400080a000902000a040100a0002500040900014000024⟩
def board334 : Board := ⟨18, 0x800004000010000182000806000021000010000004014080020400080a000902000a040100a0002500040900014000024⟩
def board345 : Board := ⟨18, 0x800004000010000182000802200021000010000004014080000400080a000902000a040100a0082500040900014000024⟩
def board348 : Board := ⟨17, 0x4000010000182000006200021000010000004014080020400080a000902000a040100a0082500040900014000024⟩
def board311 : Board := ⟨17, 0x4000010000182000002000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board352 : Board := ⟨16, 0x10000086000002000021000010004004014080000400080a000902000a040100a0002500040900014000024⟩
def board364 : Board := ⟨16, 0x10000083000002000021000010000004014080040400080a000902000a040100a0002500040900014000024⟩
def board384 : Board := ⟨16, 0x10000082080002000021000010000004014080000400080a000902000a040100a0102500040900014000024⟩
def board396 : Board := ⟨15, 0x3080002000021000010000004014080040400080a000902000a040100a0102500040900014000024⟩
def board310 : Board := ⟨15, 0x2000002000021000010000004014080000400080a000902000a040100a0002500040900014000024⟩
def board406 : Board := ⟨18, 0x20000080000c1000002000002000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board428 : Board := ⟨17, 0x8000049000002000202000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board439 : Board := ⟨17, 0x8000041800002000002000001000010008204031080000400080a000902000a040100a0002500040900014000024⟩
def board405 : Board := ⟨16, 0x1000002000002000001000010008204011080000400080a000902000a040100a0002500040900014000024⟩
def board450 : Board := ⟨16, 0x10000086000002000001000010004204011080000400080a000902000a040100a0002500040900014000024⟩
def board449 : Board := ⟨15, 0x6000002000001000010004204011080000400080a000902000a040100a0002500040900014000024⟩
def board476 : Board := ⟨18, 0x20000080000c0400002000002000001000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board489 : Board := ⟨17, 0x8000044400002000002000801000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board501 : Board := ⟨17, 0x8000040600002000002000001000010000304011080084400280a000902000a040100a0002500040900014000024⟩
def board475 : Board := ⟨16, 0x400002000002000001000010000304011080084400080a000902000a040100a0002500040900014000024⟩
def board504 : Board := ⟨15, 0x2000006000001000010000304011080024400080a000902000a040100a0002500040900014000024⟩
def board474 : Board := ⟨15, 0x2000002000001000010000304011080004400080a000902000a040100a0002500040900014000024⟩
def board512 : Board := ⟨19, 0x20000080000400001000018200180200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board521 : Board := ⟨18, 0x80000400001000018200080600000100001000020c011080020400080a000902000a040100a0012500040900014000024⟩
def board528 : Board := ⟨18, 0x80000400001000018200080220000100001000020c011080000400080a000902000a040100a0092500040900014000024⟩
def board536 : Board := ⟨17, 0x400001000018200000620000100001000020c011080020400080a000902000a040100a0092500040900014000024⟩
def board511 : Board := ⟨17, 0x400001000018200000200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board510 : Board := ⟨15, 0x200000200000100001000020c011080000400080a000902000a040100a0012500040900014000024⟩
def board404 : Board := ⟨15, 0x2000002000001000010000204011080000400080a000902000a040100a0002500040900014000024⟩
def board548 : Board := ⟨17, 0x4000010000184000002000021000010004204005080000400080a000902000a040100a0002500040900014000024⟩
def board565 : Board := ⟨16, 0x10000086000002000021000010004204015080000400080a000902000a040100a0002500040900014000024⟩
def board547 : Board := ⟨15, 0x4000002000021000010004204005080000400080a000902000a040100a0002500040900014000024⟩
def board572 : Board := ⟨14, 0x2000021000010000304005080004400080a000902000a040100a0002500040900014000024⟩
def board546 : Board := ⟨14, 0x2000021000010000204005080000400080a000902000a040100a0002500040900014000024⟩
def board581 : Board := ⟨15, 0x2000002000001000010000004010280000400088a000902000a040100a0002500040900014000024⟩
def board582 : Board := ⟨14, 0x2000001000010000204001280000400088a000902000a040100a0002500040900014000024⟩
def board1 : Board := ⟨14, 0x2000001000010000004000080000400080a000902000a040100a0002500040900014000024⟩
def board583 : Board := ⟨13, 0x1000010000004000280000400008a000902000a040100a0002500040900014000024⟩
def board587 : Board := ⟨19, 0x80000200001000004000002000008001801018010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board611 : Board := ⟨18, 0x200001000004000002000028001801008810000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board620 : Board := ⟨18, 0x200001000004000002000008001881008410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board629 : Board := ⟨18, 0x200001000004000002000008001801008050000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board636 : Board := ⟨17, 0x1000004000002000028001801000850000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board642 : Board := ⟨17, 0x1000004000002000008001881000450000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board586 : Board := ⟨17, 0x1000004000002000008001801000010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board650 : Board := ⟨17, 0x800004000002000008000881004410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board668 : Board := ⟨16, 0x4000002000008000881000450000004018080008c00004a000902000a040100a0002500040900014000024⟩
def board649 : Board := ⟨16, 0x4000002000008000881000410000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board682 : Board := ⟨16, 0x4000002000008000801800010000004018080000c00004a000902000a040100a0042500040900014000024⟩
def board689 : Board := ⟨15, 0x2000008000081800410000004018080000c00004a000902000a040100a0042500040900014000024⟩
def board585 : Board := ⟨15, 0x2000008000001000010000004018080000c00004a000902000a040100a0002500040900014000024⟩
def board705 : Board := ⟨18, 0x800002000001000001000c08000001000010008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board718 : Board := ⟨17, 0x2000001000001000428000001000810008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board725 : Board := ⟨17, 0x200000100000100041800000100001000a204009080040c00004a000902000a040100a0002500040900014000024⟩
def board704 : Board := ⟨16, 0x1000001000008000001000010008204009080040c00004a000902000a040100a0002500040900014000024⟩
def board731 : Board := ⟨15, 0x1000018000001000010002204009080040c00004a000902000a040100a0002500040900014000024⟩
def board746 : Board := ⟨15, 0x100000800000100001000020c009080040c00004a000902000a040100a0012500040900014000024⟩
def board703 : Board := ⟨15, 0x1000008000001000010000204009080040c00004a000902000a040100a0002500040900014000024⟩
def board760 : Board := ⟨14, 0x8000001000050000204009080008c00004a000902000a040100a0002500040900014000024⟩
def board781 : Board := ⟨14, 0x8000001000010000204009080000c80004a000902000a040100a0006500040900014000024⟩
def board702 : Board := ⟨14, 0x8000001000010000204009080000c00004a000902000a040100a0002500040900014000024⟩
def board801 : Board := ⟨14, 0x8000001000010000004008280000c0000ca000902000a040100a0002500040900014000024⟩
def board802 : Board := ⟨13, 0x1000010000204001280000c0000ca000902000a040100a0002500040900014000024⟩
def board584 : Board := ⟨13, 0x1000010000004000080000c00004a000902000a040100a0002500040900014000024⟩
def board0 : Board := root

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit4 :
    segmentProgram.visit 6 board4 ⟨4, 12, .empty⟩ = some ⟨27, 84, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit27 :
    segmentProgram.visit 6 board27 ⟨27, 84, .empty⟩ = some ⟨32, 100, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit32 :
    segmentProgram.visit 6 board32 ⟨32, 100, .empty⟩ = some ⟨37, 115, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit37 :
    segmentProgram.visit 6 board37 ⟨37, 115, .empty⟩ = some ⟨41, 127, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit41 :
    segmentProgram.visit 6 board41 ⟨41, 127, .empty⟩ = some ⟨46, 143, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit46 :
    segmentProgram.visit 6 board46 ⟨46, 143, .empty⟩ = some ⟨54, 167, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit54 :
    segmentProgram.visit 6 board54 ⟨54, 167, .empty⟩ = some ⟨60, 185, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit60 :
    segmentProgram.visit 6 board60 ⟨60, 185, .empty⟩ = some ⟨67, 207, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit67 :
    segmentProgram.visit 6 board67 ⟨67, 207, .empty⟩ = some ⟨72, 222, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit72 :
    segmentProgram.visit 6 board72 ⟨72, 222, .empty⟩ = some ⟨79, 243, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit79 :
    segmentProgram.visit 6 board79 ⟨79, 243, .empty⟩ = some ⟨91, 280, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit91 :
    segmentProgram.visit 6 board91 ⟨91, 280, .empty⟩ = some ⟨96, 295, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit96 :
    segmentProgram.visit 6 board96 ⟨96, 295, .empty⟩ = some ⟨102, 313, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit102 :
    segmentProgram.visit 6 board102 ⟨102, 313, .empty⟩ = some ⟨112, 343, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit112 :
    segmentProgram.visit 6 board112 ⟨112, 343, .empty⟩ = some ⟨117, 359, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit117 :
    segmentProgram.visit 6 board117 ⟨117, 359, .empty⟩ = some ⟨121, 371, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit121 :
    segmentProgram.visit 6 board121 ⟨121, 371, .empty⟩ = some ⟨126, 386, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit126 :
    segmentProgram.visit 6 board126 ⟨126, 386, .empty⟩ = some ⟨137, 419, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split3 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board3 3 9) [board4, board27, board32, board37, board41, board46, board54, board60, board67, board72, board79, board91, board96, board102, board112, board117, board121, board126] 12 = true := by
  decide +kernel

theorem visit3 :
    segmentProgram.visit 7 board3 ⟨3, 9, .empty⟩ = some ⟨137, 419, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board3 3 9 12
    [board4, board27, board32, board37, board41, board46, board54, board60, board67, board72, board79, board91, board96, board102, board112, board117, board121, board126] ⟨137, 419, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split3) rfl
    (W402.MemoSegments.forest_cons visit4 (W402.MemoSegments.forest_cons visit27 (W402.MemoSegments.forest_cons visit32 (W402.MemoSegments.forest_cons visit37 (W402.MemoSegments.forest_cons visit41 (W402.MemoSegments.forest_cons visit46 (W402.MemoSegments.forest_cons visit54 (W402.MemoSegments.forest_cons visit60 (W402.MemoSegments.forest_cons visit67 (W402.MemoSegments.forest_cons visit72 (W402.MemoSegments.forest_cons visit79 (W402.MemoSegments.forest_cons visit91 (W402.MemoSegments.forest_cons visit96 (W402.MemoSegments.forest_cons visit102 (W402.MemoSegments.forest_cons visit112 (W402.MemoSegments.forest_cons visit117 (W402.MemoSegments.forest_cons visit121 (W402.MemoSegments.forest_cons visit126 rfl))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit139 :
    segmentProgram.visit 5 board139 ⟨139, 425, .empty⟩ = some ⟨149, 455, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit149 :
    segmentProgram.visit 5 board149 ⟨149, 455, .empty⟩ = some ⟨152, 464, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit152 :
    segmentProgram.visit 5 board152 ⟨152, 464, .empty⟩ = some ⟨155, 473, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit155 :
    segmentProgram.visit 5 board155 ⟨155, 473, .empty⟩ = some ⟨161, 491, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit161 :
    segmentProgram.visit 5 board161 ⟨161, 491, .empty⟩ = some ⟨168, 512, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split138 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board138 138 422) [board139, board149, board152, board155, board161] 425 = true := by
  decide +kernel

theorem visit138 :
    segmentProgram.visit 6 board138 ⟨138, 422, .empty⟩ = some ⟨168, 512, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board138 138 422 425
    [board139, board149, board152, board155, board161] ⟨168, 512, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split138) rfl
    (W402.MemoSegments.forest_cons visit139 (W402.MemoSegments.forest_cons visit149 (W402.MemoSegments.forest_cons visit152 (W402.MemoSegments.forest_cons visit155 (W402.MemoSegments.forest_cons visit161 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit169 :
    segmentProgram.visit 5 board169 ⟨169, 515, .empty⟩ = some ⟨186, 566, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit186 :
    segmentProgram.visit 5 board186 ⟨186, 566, .empty⟩ = some ⟨206, 625, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split168 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board168 168 512) [board169, board186] 515 = true := by
  decide +kernel

theorem visit168 :
    segmentProgram.visit 6 board168 ⟨168, 512, .empty⟩ = some ⟨206, 625, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board168 168 512 515
    [board169, board186] ⟨206, 625, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split168) rfl
    (W402.MemoSegments.forest_cons visit169 (W402.MemoSegments.forest_cons visit186 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit206 :
    segmentProgram.visit 6 board206 ⟨206, 625, .empty⟩ = some ⟨218, 661, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split137 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board137 137 419) [board138, board168, board206] 422 = true := by
  decide +kernel

theorem visit137 :
    segmentProgram.visit 7 board137 ⟨137, 419, .empty⟩ = some ⟨218, 661, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board137 137 419 422
    [board138, board168, board206] ⟨218, 661, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split137) rfl
    (W402.MemoSegments.forest_cons visit138 (W402.MemoSegments.forest_cons visit168 (W402.MemoSegments.forest_cons visit206 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit219 :
    segmentProgram.visit 6 board219 ⟨219, 664, .empty⟩ = some ⟨243, 737, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit243 :
    segmentProgram.visit 6 board243 ⟨243, 737, .empty⟩ = some ⟨250, 758, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit250 :
    segmentProgram.visit 6 board250 ⟨250, 758, .empty⟩ = some ⟨258, 782, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit258 :
    segmentProgram.visit 6 board258 ⟨258, 782, .empty⟩ = some ⟨262, 794, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit262 :
    segmentProgram.visit 6 board262 ⟨262, 794, .empty⟩ = some ⟨270, 818, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit270 :
    segmentProgram.visit 6 board270 ⟨270, 818, .empty⟩ = some ⟨274, 830, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split218 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board218 218 661) [board219, board243, board250, board258, board262, board270] 664 = true := by
  decide +kernel

theorem visit218 :
    segmentProgram.visit 7 board218 ⟨218, 661, .empty⟩ = some ⟨274, 830, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board218 218 661 664
    [board219, board243, board250, board258, board262, board270] ⟨274, 830, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split218) rfl
    (W402.MemoSegments.forest_cons visit219 (W402.MemoSegments.forest_cons visit243 (W402.MemoSegments.forest_cons visit250 (W402.MemoSegments.forest_cons visit258 (W402.MemoSegments.forest_cons visit262 (W402.MemoSegments.forest_cons visit270 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit274 :
    segmentProgram.visit 7 board274 ⟨274, 830, .empty⟩ = some ⟨290, 879, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit290 :
    segmentProgram.visit 7 board290 ⟨290, 879, .empty⟩ = some ⟨310, 936, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split2 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board2 2 6) [board3, board137, board218, board274, board290] 9 = true := by
  decide +kernel

theorem visit2 :
    segmentProgram.visit 8 board2 ⟨2, 6, .empty⟩ = some ⟨310, 936, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board2 2 6 9
    [board3, board137, board218, board274, board290] ⟨310, 936, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split2) rfl
    (W402.MemoSegments.forest_cons visit3 (W402.MemoSegments.forest_cons visit137 (W402.MemoSegments.forest_cons visit218 (W402.MemoSegments.forest_cons visit274 (W402.MemoSegments.forest_cons visit290 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit312 :
    segmentProgram.visit 6 board312 ⟨312, 942, .empty⟩ = some ⟨325, 982, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit325 :
    segmentProgram.visit 6 board325 ⟨325, 982, .empty⟩ = some ⟨334, 1009, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit334 :
    segmentProgram.visit 6 board334 ⟨334, 1009, .empty⟩ = some ⟨345, 1042, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit345 :
    segmentProgram.visit 6 board345 ⟨345, 1042, .empty⟩ = some ⟨348, 1051, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit348 :
    segmentProgram.visit 6 board348 ⟨348, 1051, .empty⟩ = some ⟨352, 1063, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split311 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board311 311 939) [board312, board325, board334, board345, board348] 942 = true := by
  decide +kernel

theorem visit311 :
    segmentProgram.visit 7 board311 ⟨311, 939, .empty⟩ = some ⟨352, 1063, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board311 311 939 942
    [board312, board325, board334, board345, board348] ⟨352, 1063, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split311) rfl
    (W402.MemoSegments.forest_cons visit312 (W402.MemoSegments.forest_cons visit325 (W402.MemoSegments.forest_cons visit334 (W402.MemoSegments.forest_cons visit345 (W402.MemoSegments.forest_cons visit348 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit352 :
    segmentProgram.visit 7 board352 ⟨352, 1063, .empty⟩ = some ⟨364, 1099, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit364 :
    segmentProgram.visit 7 board364 ⟨364, 1099, .empty⟩ = some ⟨384, 1159, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit384 :
    segmentProgram.visit 7 board384 ⟨384, 1159, .empty⟩ = some ⟨396, 1195, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit396 :
    segmentProgram.visit 7 board396 ⟨396, 1195, .empty⟩ = some ⟨404, 1219, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split310 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board310 310 936) [board311, board352, board364, board384, board396] 939 = true := by
  decide +kernel

theorem visit310 :
    segmentProgram.visit 8 board310 ⟨310, 936, .empty⟩ = some ⟨404, 1219, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board310 310 936 939
    [board311, board352, board364, board384, board396] ⟨404, 1219, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split310) rfl
    (W402.MemoSegments.forest_cons visit311 (W402.MemoSegments.forest_cons visit352 (W402.MemoSegments.forest_cons visit364 (W402.MemoSegments.forest_cons visit384 (W402.MemoSegments.forest_cons visit396 rfl)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit406 :
    segmentProgram.visit 6 board406 ⟨406, 1225, .empty⟩ = some ⟨428, 1291, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit428 :
    segmentProgram.visit 6 board428 ⟨428, 1291, .empty⟩ = some ⟨439, 1324, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit439 :
    segmentProgram.visit 6 board439 ⟨439, 1324, .empty⟩ = some ⟨449, 1354, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split405 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board405 405 1222) [board406, board428, board439] 1225 = true := by
  decide +kernel

theorem visit405 :
    segmentProgram.visit 7 board405 ⟨405, 1222, .empty⟩ = some ⟨449, 1354, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board405 405 1222 1225
    [board406, board428, board439] ⟨449, 1354, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split405) rfl
    (W402.MemoSegments.forest_cons visit406 (W402.MemoSegments.forest_cons visit428 (W402.MemoSegments.forest_cons visit439 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit450 :
    segmentProgram.visit 6 board450 ⟨450, 1357, .empty⟩ = some ⟨474, 1429, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split449 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board449 449 1354) [board450] 1357 = true := by
  decide +kernel

theorem visit449 :
    segmentProgram.visit 7 board449 ⟨449, 1354, .empty⟩ = some ⟨474, 1429, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board449 449 1354 1357
    [board450] ⟨474, 1429, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split449) rfl
    (W402.MemoSegments.forest_cons visit450 rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit476 :
    segmentProgram.visit 5 board476 ⟨476, 1435, .empty⟩ = some ⟨489, 1474, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit489 :
    segmentProgram.visit 5 board489 ⟨489, 1474, .empty⟩ = some ⟨501, 1510, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit501 :
    segmentProgram.visit 5 board501 ⟨501, 1510, .empty⟩ = some ⟨504, 1519, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split475 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board475 475 1432) [board476, board489, board501] 1435 = true := by
  decide +kernel

theorem visit475 :
    segmentProgram.visit 6 board475 ⟨475, 1432, .empty⟩ = some ⟨504, 1519, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board475 475 1432 1435
    [board476, board489, board501] ⟨504, 1519, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split475) rfl
    (W402.MemoSegments.forest_cons visit476 (W402.MemoSegments.forest_cons visit489 (W402.MemoSegments.forest_cons visit501 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit504 :
    segmentProgram.visit 6 board504 ⟨504, 1519, .empty⟩ = some ⟨510, 1536, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split474 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board474 474 1429) [board475, board504] 1432 = true := by
  decide +kernel

theorem visit474 :
    segmentProgram.visit 7 board474 ⟨474, 1429, .empty⟩ = some ⟨510, 1536, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board474 474 1429 1432
    [board475, board504] ⟨510, 1536, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split474) rfl
    (W402.MemoSegments.forest_cons visit475 (W402.MemoSegments.forest_cons visit504 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit512 :
    segmentProgram.visit 5 board512 ⟨512, 1542, .empty⟩ = some ⟨521, 1569, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit521 :
    segmentProgram.visit 5 board521 ⟨521, 1569, .empty⟩ = some ⟨528, 1590, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit528 :
    segmentProgram.visit 5 board528 ⟨528, 1590, .empty⟩ = some ⟨536, 1614, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit536 :
    segmentProgram.visit 5 board536 ⟨536, 1614, .empty⟩ = some ⟨546, 1643, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split511 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board511 511 1539) [board512, board521, board528, board536] 1542 = true := by
  decide +kernel

theorem visit511 :
    segmentProgram.visit 6 board511 ⟨511, 1539, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board511 511 1539 1542
    [board512, board521, board528, board536] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split511) rfl
    (W402.MemoSegments.forest_cons visit512 (W402.MemoSegments.forest_cons visit521 (W402.MemoSegments.forest_cons visit528 (W402.MemoSegments.forest_cons visit536 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split510 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board510 510 1536) [board511] 1539 = true := by
  decide +kernel

theorem visit510 :
    segmentProgram.visit 7 board510 ⟨510, 1536, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board510 510 1536 1539
    [board511] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split510) rfl
    (W402.MemoSegments.forest_cons visit511 rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split404 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board404 404 1219) [board405, board449, board474, board510] 1222 = true := by
  decide +kernel

theorem visit404 :
    segmentProgram.visit 8 board404 ⟨404, 1219, .empty⟩ = some ⟨546, 1643, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board404 404 1219 1222
    [board405, board449, board474, board510] ⟨546, 1643, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split404) rfl
    (W402.MemoSegments.forest_cons visit405 (W402.MemoSegments.forest_cons visit449 (W402.MemoSegments.forest_cons visit474 (W402.MemoSegments.forest_cons visit510 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit548 :
    segmentProgram.visit 6 board548 ⟨548, 1649, .empty⟩ = some ⟨565, 1700, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit565 :
    segmentProgram.visit 6 board565 ⟨565, 1700, .empty⟩ = some ⟨572, 1721, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split547 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board547 547 1646) [board548, board565] 1649 = true := by
  decide +kernel

theorem visit547 :
    segmentProgram.visit 7 board547 ⟨547, 1646, .empty⟩ = some ⟨572, 1721, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board547 547 1646 1649
    [board548, board565] ⟨572, 1721, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split547) rfl
    (W402.MemoSegments.forest_cons visit548 (W402.MemoSegments.forest_cons visit565 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit572 :
    segmentProgram.visit 7 board572 ⟨572, 1721, .empty⟩ = some ⟨581, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split546 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board546 546 1643) [board547, board572] 1646 = true := by
  decide +kernel

theorem visit546 :
    segmentProgram.visit 8 board546 ⟨546, 1643, .empty⟩ = some ⟨581, 1746, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board546 546 1643 1646
    [board547, board572] ⟨581, 1746, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split546) rfl
    (W402.MemoSegments.forest_cons visit547 (W402.MemoSegments.forest_cons visit572 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit581 :
    segmentProgram.visit 8 board581 ⟨581, 1746, .empty⟩ = some ⟨582, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit582 :
    segmentProgram.visit 8 board582 ⟨582, 1746, .empty⟩ = some ⟨583, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split1 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board1 1 3) [board2, board310, board404, board546, board581, board582] 6 = true := by
  decide +kernel

theorem visit1 :
    segmentProgram.visit 9 board1 ⟨1, 3, .empty⟩ = some ⟨583, 1746, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 8 board1 1 3 6
    [board2, board310, board404, board546, board581, board582] ⟨583, 1746, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split1) rfl
    (W402.MemoSegments.forest_cons visit2 (W402.MemoSegments.forest_cons visit310 (W402.MemoSegments.forest_cons visit404 (W402.MemoSegments.forest_cons visit546 (W402.MemoSegments.forest_cons visit581 (W402.MemoSegments.forest_cons visit582 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit583 :
    segmentProgram.visit 9 board583 ⟨583, 1746, .empty⟩ = some ⟨584, 1746, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit587 :
    segmentProgram.visit 6 board587 ⟨587, 1755, .empty⟩ = some ⟨611, 1828, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit611 :
    segmentProgram.visit 6 board611 ⟨611, 1828, .empty⟩ = some ⟨620, 1855, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit620 :
    segmentProgram.visit 6 board620 ⟨620, 1855, .empty⟩ = some ⟨629, 1882, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit629 :
    segmentProgram.visit 6 board629 ⟨629, 1882, .empty⟩ = some ⟨636, 1903, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit636 :
    segmentProgram.visit 6 board636 ⟨636, 1903, .empty⟩ = some ⟨642, 1921, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit642 :
    segmentProgram.visit 6 board642 ⟨642, 1921, .empty⟩ = some ⟨649, 1942, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split586 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board586 586 1752) [board587, board611, board620, board629, board636, board642] 1755 = true := by
  decide +kernel

theorem visit586 :
    segmentProgram.visit 7 board586 ⟨586, 1752, .empty⟩ = some ⟨649, 1942, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board586 586 1752 1755
    [board587, board611, board620, board629, board636, board642] ⟨649, 1942, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split586) rfl
    (W402.MemoSegments.forest_cons visit587 (W402.MemoSegments.forest_cons visit611 (W402.MemoSegments.forest_cons visit620 (W402.MemoSegments.forest_cons visit629 (W402.MemoSegments.forest_cons visit636 (W402.MemoSegments.forest_cons visit642 rfl))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit650 :
    segmentProgram.visit 6 board650 ⟨650, 1945, .empty⟩ = some ⟨668, 1999, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit668 :
    segmentProgram.visit 6 board668 ⟨668, 1999, .empty⟩ = some ⟨682, 2040, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split649 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board649 649 1942) [board650, board668] 1945 = true := by
  decide +kernel

theorem visit649 :
    segmentProgram.visit 7 board649 ⟨649, 1942, .empty⟩ = some ⟨682, 2040, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board649 649 1942 1945
    [board650, board668] ⟨682, 2040, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split649) rfl
    (W402.MemoSegments.forest_cons visit650 (W402.MemoSegments.forest_cons visit668 rfl))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit682 :
    segmentProgram.visit 7 board682 ⟨682, 2040, .empty⟩ = some ⟨689, 2061, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit689 :
    segmentProgram.visit 7 board689 ⟨689, 2061, .empty⟩ = some ⟨702, 2100, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split585 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board585 585 1749) [board586, board649, board682, board689] 1752 = true := by
  decide +kernel

theorem visit585 :
    segmentProgram.visit 8 board585 ⟨585, 1749, .empty⟩ = some ⟨702, 2100, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board585 585 1749 1752
    [board586, board649, board682, board689] ⟨702, 2100, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split585) rfl
    (W402.MemoSegments.forest_cons visit586 (W402.MemoSegments.forest_cons visit649 (W402.MemoSegments.forest_cons visit682 (W402.MemoSegments.forest_cons visit689 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit705 :
    segmentProgram.visit 5 board705 ⟨705, 2109, .empty⟩ = some ⟨718, 2148, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit718 :
    segmentProgram.visit 5 board718 ⟨718, 2148, .empty⟩ = some ⟨725, 2169, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit725 :
    segmentProgram.visit 5 board725 ⟨725, 2169, .empty⟩ = some ⟨731, 2187, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split704 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board704 704 2106) [board705, board718, board725] 2109 = true := by
  decide +kernel

theorem visit704 :
    segmentProgram.visit 6 board704 ⟨704, 2106, .empty⟩ = some ⟨731, 2187, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 5 board704 704 2106 2109
    [board705, board718, board725] ⟨731, 2187, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split704) rfl
    (W402.MemoSegments.forest_cons visit705 (W402.MemoSegments.forest_cons visit718 (W402.MemoSegments.forest_cons visit725 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit731 :
    segmentProgram.visit 6 board731 ⟨731, 2187, .empty⟩ = some ⟨746, 2230, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit746 :
    segmentProgram.visit 6 board746 ⟨746, 2230, .empty⟩ = some ⟨760, 2271, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split703 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board703 703 2103) [board704, board731, board746] 2106 = true := by
  decide +kernel

theorem visit703 :
    segmentProgram.visit 7 board703 ⟨703, 2103, .empty⟩ = some ⟨760, 2271, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 6 board703 703 2103 2106
    [board704, board731, board746] ⟨760, 2271, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split703) rfl
    (W402.MemoSegments.forest_cons visit704 (W402.MemoSegments.forest_cons visit731 (W402.MemoSegments.forest_cons visit746 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit760 :
    segmentProgram.visit 7 board760 ⟨760, 2271, .empty⟩ = some ⟨781, 2324, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit781 :
    segmentProgram.visit 7 board781 ⟨781, 2324, .empty⟩ = some ⟨801, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split702 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board702 702 2100) [board703, board760, board781] 2103 = true := by
  decide +kernel

theorem visit702 :
    segmentProgram.visit 8 board702 ⟨702, 2100, .empty⟩ = some ⟨801, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 7 board702 702 2100 2103
    [board703, board760, board781] ⟨801, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split702) rfl
    (W402.MemoSegments.forest_cons visit703 (W402.MemoSegments.forest_cons visit760 (W402.MemoSegments.forest_cons visit781 rfl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit801 :
    segmentProgram.visit 8 board801 ⟨801, 2381, .empty⟩ = some ⟨802, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem visit802 :
    segmentProgram.visit 8 board802 ⟨802, 2381, .empty⟩ = some ⟨803, 2381, .empty⟩ := by
  apply W402.MemoSegments.endsAt_sound
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split584 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board584 584 1746) [board585, board702, board801, board802] 1749 = true := by
  decide +kernel

theorem visit584 :
    segmentProgram.visit 9 board584 ⟨584, 1746, .empty⟩ = some ⟨803, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 8 board584 584 1746 1749
    [board585, board702, board801, board802] ⟨803, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split584) rfl
    (W402.MemoSegments.forest_cons visit585 (W402.MemoSegments.forest_cons visit702 (W402.MemoSegments.forest_cons visit801 (W402.MemoSegments.forest_cons visit802 rfl))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split0 : W402.MemoSegments.splitMatches
    (segmentProgram.decode board0 0 0) [board1, board583, board584] 3 = true := by
  decide +kernel

theorem visit0 :
    segmentProgram.visit 10 board0 ⟨0, 0, .empty⟩ = some ⟨803, 2381, .empty⟩ :=
  W402.MemoSegments.visit_split segmentProgram 9 board0 0 0 3
    [board1, board583, board584] ⟨803, 2381, .empty⟩
    (W402.MemoSegments.splitMatches_sound _ _ _ split0) rfl
    (W402.MemoSegments.forest_cons visit1 (W402.MemoSegments.forest_cons visit583 (W402.MemoSegments.forest_cons visit584 rfl)))

end Segments

theorem checked : (base.closeWhen W402.Seeded.Negative2467.contains).check
    10 root 803 2381 = true := by
  change Segments.segmentProgram.check 10 root 803 2381 = true
  rw [Program.check, Segments.visit0]

end W402.Seeded.Diagram2139

#print axioms W402.Seeded.Diagram2139.checked
