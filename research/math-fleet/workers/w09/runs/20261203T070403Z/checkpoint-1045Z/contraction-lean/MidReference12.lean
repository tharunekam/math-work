import CachedGrid

namespace MO121687.InfiniteGrid
open MO121687.TopBox
set_option maxHeartbeats 0
set_option maxRecDepth 10000000
def ref12U : Array ℕ := #[85635882025846796875,1018694666185725375000,5554100484334346175000,18352679861278709100000,40934455516678164210000,64925605967322583929600,75087874727425249240320,63190834835547482477568,38071054771416557573760,16014015102262520249280,4464083855940437060640,740454100506866753280,55265777066816866368]
def ref12V : Array ℕ := #[410301669174806505895464883390659,986849528080015647852181958201400,1087877601876674665763660345535000,722904641592267091812745170280000,313580537723198575149863953410000,93471893958976476689997859608000,19615904733511194168998277340000,2917628461222510016631970320000,304972581281329295045585874000,21826219267418999951744798000,1014113210586529415021860200,27434725868316187747872000,326402458552533531896000]
theorem ref12U_edges : RefOK 229 229 114 12 (weight ref12U) := by decide +kernel
theorem ref12V_edges : RefOK 229 3893 650 12 (weight ref12V) := by decide +kernel
theorem ref12_d2 : certGap 12 2 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d3 : certGap 12 3 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d4 : certGap 12 4 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d5 : certGap 12 5 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d6 : certGap 12 6 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d7 : certGap 12 7 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d8 : certGap 12 8 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d9 : certGap 12 9 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d10 : certGap 12 10 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d11 : certGap 12 11 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d12 : certGap 12 12 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d13 : certGap 12 13 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d14 : certGap 12 14 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d15 : certGap 12 15 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d16 : certGap 12 16 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d17 : certGap 12 17 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d18 : certGap 12 18 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d19 : certGap 12 19 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d20 : certGap 12 20 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d21 : certGap 12 21 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d22 : certGap 12 22 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d23 : certGap 12 23 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d24 : certGap 12 24 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d25 : certGap 12 25 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d26 : certGap 12 26 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d27 : certGap 12 27 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d28 : certGap 12 28 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d29 : certGap 12 29 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d30 : certGap 12 30 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d31 : certGap 12 31 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d32 : certGap 12 32 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d33 : certGap 12 33 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d34 : certGap 12 34 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d35 : certGap 12 35 0 0 13 13 ref12U ref12V = true := by decide +kernel
theorem ref12_d36 : certGap 12 36 0 0 13 13 ref12U ref12V = true := by decide +kernel
end MO121687.InfiniteGrid
