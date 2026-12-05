import PhysicalSeed080x096

/-! Canonical Erdős 107 proof component PhysicalSeed096x112. -/
namespace Joined768x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 128 5362 1045 := combine 17329 Joined768x64.chunk Joined832x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x128

namespace Joined896x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 128 6407 808 := combine 17329 Joined896x64.chunk Joined960x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x128

namespace Joined1024x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 128 7215 1447 := combine 17329 Joined1024x64.chunk Joined1088x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x128

namespace Joined1152x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 128 8662 1188 := combine 17329 Joined1152x64.chunk Joined1216x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x128

namespace Joined1280x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 128 9850 1252 := combine 17329 Joined1280x64.chunk Joined1344x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x128

namespace Joined1408x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 128 11102 1178 := combine 17329 Joined1408x64.chunk Joined1472x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x128

namespace Joined1536x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 128 12280 1505 := combine 17329 Joined1536x64.chunk Joined1600x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x128

namespace Joined1664x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 128 13785 1925 := combine 17329 Joined1664x64.chunk Joined1728x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x128

namespace Joined1792x107
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 107 15710 1619 := combine 17329 Joined1792x64.chunk Joined1856x43.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x107

namespace Joined0x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 256 0 944 := combine 17329 Joined0x128.chunk Joined128x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x256

namespace Joined256x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 256 944 2148 := combine 17329 Joined256x128.chunk Joined384x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x256

namespace Joined512x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 256 3092 2270 := combine 17329 Joined512x128.chunk Joined640x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x256

namespace Joined768x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 256 5362 1853 := combine 17329 Joined768x128.chunk Joined896x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x256

namespace Joined1024x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 256 7215 2635 := combine 17329 Joined1024x128.chunk Joined1152x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x256

namespace Joined1280x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 256 9850 2430 := combine 17329 Joined1280x128.chunk Joined1408x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x256

namespace Joined1536x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 256 12280 3430 := combine 17329 Joined1536x128.chunk Joined1664x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x256

