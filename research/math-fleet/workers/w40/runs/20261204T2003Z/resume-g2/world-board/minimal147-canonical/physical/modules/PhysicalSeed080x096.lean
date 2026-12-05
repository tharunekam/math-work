import PhysicalSeed064x080

/-! Canonical Erdős 107 proof component PhysicalSeed080x096. -/
namespace Joined1280x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 64 9850 692 := combine 17329 Disjoint1280x32.chunk Disjoint1312x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x64

namespace Joined1344x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1344 64 10542 560 := combine 17329 Disjoint1344x32.chunk Disjoint1376x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1344x64

namespace Joined1408x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 64 11102 771 := combine 17329 Disjoint1408x32.chunk Disjoint1440x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x64

namespace Joined1472x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1472 64 11873 407 := combine 17329 Disjoint1472x32.chunk Disjoint1504x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1472x64

namespace Joined1536x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 64 12280 725 := combine 17329 Disjoint1536x32.chunk Disjoint1568x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x64

namespace Joined1600x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 64 13005 780 := combine 17329 Disjoint1600x32.chunk Disjoint1632x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1600x64

namespace Joined1664x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 64 13785 1159 := combine 17329 Disjoint1664x32.chunk Disjoint1696x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x64

namespace Joined1728x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 64 14944 766 := combine 17329 Disjoint1728x32.chunk Disjoint1760x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1728x64

namespace Joined1792x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 64 15710 997 := combine 17329 Disjoint1792x32.chunk Disjoint1824x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x64

namespace Joined1856x43
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 43 16707 622 := combine 17329 Disjoint1856x32.chunk Disjoint1888x11.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1856x43

namespace Joined0x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 128 0 572 := combine 17329 Joined0x64.chunk Joined64x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x128

namespace Joined128x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 128 572 372 := combine 17329 Joined128x64.chunk Joined192x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x128

namespace Joined256x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 128 944 1054 := combine 17329 Joined256x64.chunk Joined320x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x128

namespace Joined384x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 128 1998 1094 := combine 17329 Joined384x64.chunk Joined448x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x128

namespace Joined512x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 128 3092 1334 := combine 17329 Joined512x64.chunk Joined576x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x128

namespace Joined640x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 128 4426 936 := combine 17329 Joined640x64.chunk Joined704x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x128

