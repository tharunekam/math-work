import PhysicalSeed048x064

/-! Canonical Erdős 107 proof component PhysicalSeed064x080. -/
namespace Joined256x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 64 944 496 := combine 17329 Disjoint256x32.chunk Disjoint288x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x64

namespace Joined320x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 320 64 1440 558 := combine 17329 Disjoint320x32.chunk Disjoint352x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined320x64

namespace Joined384x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 64 1998 508 := combine 17329 Disjoint384x32.chunk Disjoint416x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x64

namespace Joined448x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 448 64 2506 586 := combine 17329 Disjoint448x32.chunk Disjoint480x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined448x64

namespace Joined512x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 64 3092 500 := combine 17329 Disjoint512x32.chunk Disjoint544x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x64

namespace Joined576x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 576 64 3592 834 := combine 17329 Disjoint576x32.chunk Disjoint608x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined576x64

namespace Joined640x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 64 4426 359 := combine 17329 Disjoint640x32.chunk Disjoint672x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x64

namespace Joined704x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 704 64 4785 577 := combine 17329 Disjoint704x32.chunk Disjoint736x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined704x64

namespace Joined768x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 64 5362 600 := combine 17329 Disjoint768x32.chunk Disjoint800x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x64

namespace Joined832x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 832 64 5962 445 := combine 17329 Disjoint832x32.chunk Disjoint864x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined832x64

namespace Joined896x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 64 6407 484 := combine 17329 Disjoint896x32.chunk Disjoint928x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x64

namespace Joined960x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 960 64 6891 324 := combine 17329 Disjoint960x32.chunk Disjoint992x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined960x64

namespace Joined1024x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 64 7215 847 := combine 17329 Disjoint1024x32.chunk Disjoint1056x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x64

namespace Joined1088x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1088 64 8062 600 := combine 17329 Disjoint1088x32.chunk Disjoint1120x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1088x64

namespace Joined1152x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 64 8662 454 := combine 17329 Disjoint1152x32.chunk Disjoint1184x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x64

namespace Joined1216x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1216 64 9116 734 := combine 17329 Disjoint1216x32.chunk Disjoint1248x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1216x64

