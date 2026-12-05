import PhysicalSeed032x048

/-! Canonical Erdős 107 proof component PhysicalSeed048x064. -/
namespace Disjoint1536x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 32 12280 410 := independently 1536 32 12280 410 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1536x32

namespace Disjoint1568x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1568 32 12690 315 := independently 1568 32 12690 315 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1568x32

namespace Disjoint1600x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 32 13005 416 := independently 1600 32 13005 416 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1600x32

namespace Disjoint1632x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1632 32 13421 364 := independently 1632 32 13421 364 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1632x32

namespace Disjoint1664x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 32 13785 613 := independently 1664 32 13785 613 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1664x32

namespace Disjoint1696x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1696 32 14398 546 := independently 1696 32 14398 546 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1696x32

namespace Disjoint1728x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 32 14944 372 := independently 1728 32 14944 372 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1728x32

namespace Disjoint1760x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1760 32 15316 394 := independently 1760 32 15316 394 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1760x32

namespace Disjoint1792x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 32 15710 447 := independently 1792 32 15710 447 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1792x32

namespace Disjoint1824x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1824 32 16157 550 := independently 1824 32 16157 550 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1824x32

namespace Disjoint1856x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 32 16707 466 := independently 1856 32 16707 466 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1856x32

namespace Disjoint1888x11
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1888 11 17173 156 := independently 1888 11 17173 156 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1888x11

namespace Joined0x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 64 0 184 := combine 17329 Disjoint0x32.chunk Disjoint32x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x64

namespace Joined64x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 64 64 184 388 := combine 17329 Disjoint64x32.chunk Disjoint96x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined64x64

namespace Joined128x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 64 572 183 := combine 17329 Disjoint128x32.chunk Disjoint160x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x64

namespace Joined192x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 192 64 755 189 := combine 17329 Disjoint192x32.chunk Disjoint224x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined192x64

