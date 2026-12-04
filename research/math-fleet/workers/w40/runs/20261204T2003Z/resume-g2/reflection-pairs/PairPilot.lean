import PairCheck

namespace W40PairPilot
open W40Reflection W40Coloring W40Rules
def leafWords : Array Nat := #[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1cded5e0049138,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1cde34df7bf138,0x1,0x1,0x1cde34db7bd359,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x39bdabc00977bd138,0x1,0x1,0x1,0x39bdabc80915e1138,0x39bdabc00977be469,0x39bdabc00977be468,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x39bc69bef7804b39a,0x1,0x1,0x39bc69bef78049359,0x1,0x1,0x737b579012ef7af7b136,0x1,0x1,0x737b579012ef7de2a027,0x1,0x737b579012ef7de2868f,0x737b579012ef7de2868e,0x1,0x1,0x1,0x1,0x737b578012ef7a27224d,0x1,0x1,0x737b5790122bc77bd57e,0x1,0x1,0x737b5790122bc77be247,0x737b5790122bc77be246,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x7378d36def809048c46a,0x1,0x1,0x7378d36def809626c469,0x7378d36def809626c468,0x1,0x7378d36def4d6004b79a,0x1,0x1,0x7378d36def4d6004848d,0x1,0x1,0x1,0x1,0x1,0xe6f6af2025def5ef08d0247,0xe6f6af2025def5ef08d0246,0xe6f6af2025defbc5404d159,0x1,0xe6f6af2025def5ef08d2d17,0x1,0x1,0x1,0xe6f6af002489ccd5f7be247,0xe6f6af002489ccd5f7be246,0x1,0x1,0x1,0xe6f6af002489ccd5af36f14,0xe6f6af002489ccd5af34f15,0xe6f6af002489ccd5af34f14,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0xe6f1a6dbdf012091ef34d57,0x1,0x1,0xe6f1a6dbdf012091ef37136,0xe6f1a6fbdf89cde69e29357,0xe6f1a6fbdf89cde69e29356,0xe6f1a6fbdf89cde69e2b157,0x1,0xe6f1a6dbdf012c4de6f2d57,0x1,0x1,0x1,0x1,0xe6f1a6dbdf01209188d6f34,0xe6f1a6fbde012ce6c8d37bd,0xe6f1a6fbde012ce6c8d37bc,0xe6f1a6dbde9ac0096f3737b,0x1,0xe6f1a6fbde012ce6c8d0247,0xe6f1a6fbde012ce6c8d0246,0xe6f1a6fbde0124d61a70ad3,0xe6f1a6fbde0124d61a70ad2,0x1,0xe6f1a6dbde9ac0090919136,0x1cded5e404bbdebdec4dde2b379,0x1,0x1,0xe6f1a6fbde0124d61a72f14,0x1cded5e404bbdebdec4dde28469,0x1cded5e404bbdebdec4dde28468,0x1cded5e404bbdf78a809a2b0269,0x1cded5e404bbdf78a809a2b0268,0x1,0x1cded5e00491399abef79e2d178,0x1,0x1,0x1cded5e404bbdebde11a5a2caf1,0x1cded5e404bbdebde11a5a2caf0,0x1,0x1,0x1,0x1,0x1,0x1cded5e00491399ab5e6de2a246,0x1,0x1cded5e4048af1def55fef7b136,0x1cded5e4048af1def55fef78f15,0x1,0x1,0x1cded5e4048af089cab48494f14,0x1cded5e4048af089cab484968ad,0x1,0x1cded5e4048af089cab4ef7b37b,0x1,0x1,0x1,0x1,0x1,0x1cded5e4048af089cab4ef79bdf,0x1,0x1cde34df7bf139bcddef404a68b,0x1cde34df7bf139bcddef404a68a,0x1cde34db7be024123de6e26e46d,0x1,0x1cde34db7be024123de69aacd35,0x1,0x1,0x1cde34df7bf139bcddef4048248,0x1cde34df7bf139bcd3c562ad159,0x1,0x1,0x1cde34db7be02589bcde5aac468,0x1,0x1,0x1cde34db7be02589bcde15e1357,0x1cde34db7be02589bcde15e1356,0x1cde34db7be02412311ade6a6d3,0x1cde34db7be02412311ade6a6d2,0x1cde34db7bd358012de6e6f4f15,0x1cde34db7bd358012de6e6f4f14,0x1,0x1cde34db7bd358012123226e8f0,0x1,0x39bdabc80977bd7bd89bbc566f0468,0x1cde34df7bc0249ac34e5e2a469,0x1cde34df7bc0249ac34e5e2a468,0x39bdabc0092273357def3c5a2f2d37,0x1,0x39bdabc0092273357def3c5da6a247,0x39bdabc0092273357def3c5da6a246,0x39bdabc0092273357def3c5da6935b,0x39bdabc0092273357def3c5da6935a,0x39bdabc00977bd1391264d5c8d3179,0x1,0x1,0x39bdabc00977bd1391264d5c8d068a,0x1,0x39bdabc00977bd1391264d588d2f14,0x39bdabc00977bd1391264d588d0f15,0x39bdabc00977bd1391264d588d0f14,0x39bdabc0092273356bcdbc5448e68b,0x39bdabc0092273356bcdbc5448e68a,0x39bdabc80915e3bdeabfdef1e28247,0x39bdabc80915e3bdeabfdef1e28246,0x39bdabc80915e11395690929e2bbdf,0x39bdabc80915e11395690929e2bbde,0x39bdabc80915e3bdeabfdef626eb15,0x39bdabc80915e3bdeabfdef626eb14,0x39bdabc80915e1139569092d159bdf,0x39bdabc80915e1139569092d159bde,0x1,0x39bc69bef7e27379bbde0091e2e246,0x39bdabc80915e1139569def66f4247,0x39bdabc80915e1139569def66f4246,0x39bc69bef7e27379bbde0091e2cf15,0x1,0x1,0x1,0x39bc69bef7e27379bbde0095e2c247,0x1,0x39bdabc80915e1139569def37bcf15,0x39bdabc80915e1139569def37bcf14,0x1,0x1,0x39bc69b6f7c048247bcd3559a688f1,0x39bc69b6f7c048247bcd3559a688f0,0x39bc69bef7e27379bbde809049359b,0x39bc69bef7e27379bbde809049359a,0x39bc69b6f7c04b1379bcb5588d337d,0x39bc69b6f7c04b1379bcb5588d337c,0x39bc69b6f7c04b1379bc2bc55e79df,0x39bc69b6f7c04b1379bc2bc55e79de,0x39bc69bef7e27379a78ac55a2b0247,0x39bc69bef7e27379a78ac55a2b0246,0x39bc69b6f7c04b1379bc2bc55e4469,0x39bc69b6f7c04b1379bc2bc55e4468,0x39bc69b6f7a6b002424644dd1e2d35,0x39bc69b6f7a6b002424644dd1e2d34,0x737b579012ef7af7b13778acde08d2d15,0x737b579012ef7af7b13778acde08d2d14,0x737b57801244e66afbde78b45e5a6c247,0x737b57801244e66afbde78b45e5a6c246,0x737b578012ef7a27224c9ab91a0d16247,0x1,0x737b578012ef7a27224c9ab91a62f135b,0x737b578012ef7a27224c9ab91a62f135a,0x737b578012ef7a27224c9ab11a5e2b157,0x737b578012ef7a27224c9ab11a5e2b156,0x1,0x7378d37defc4e6f377bc0123c5c48f156,0x7378d37defc4e6f377bc012bc5c8d2249,0x1,0x7378d37defc4e6f377bc0123c59e28d35,0x7378d37defc4e6f377bc0123c59e28d34,0x7378d37defc4e6f377bc012bc5c8d0247,0x7378d37defc4e6f377bc012bc5c8d0246,0x7378d37defc4e6f377bc012bc5848c6ad,0x1,0x1,0x7378d36def809048f79b89b91b15e0ad2,0x7378d36def809048f79b89b91b15e2269,0x1,0xe6f6af0025def44e44993572341a2c48c8cf,0xe6f6af0025def44e44993572341a2c48c8ce,0xe6f1a6fbdf89cde6ef7802478b891e2af17b,0xe6f1a6fbdf89cde6ef7802478b891e2af17a,0xe6f1a6fbdf89cde6ef7802578b91a44919df,0xe6f1a6fbdf89cde6ef7802578b91a44919de,0xe6f1a6dbdf012091ef371372362bc15a77bd,0xe6f1a6dbdf012091ef371372362bc15a77bc,0xe6f1a6fbdf89cde6ef7802578b0918d58027,0xe6f1a6fbdf89cde6ef7802578b0918d58026,0xe6f1a6dbdf012091ef371372362bc44d0249,0xe6f1a6dbdf012091ef371372362bc44d0248]

def fields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 2^width :: fields width n (w >>> width)

def unpack (width w : Nat) := fields width (w.log2 / width) w

def label (wire : Nat) : W40Reflection.Label :=
  let point (x : Nat) : W40Coloring.Point := ⟨x%16,Nat.mod_lt _ (by decide)⟩
  ((point (wire >>> 9), point (wire >>> 5), point (wire >>> 1)), wire.testBit 0)

def cube (node : Nat) : W40Reflection.Cube :=
  (unpack 13 ((leafWords[node]?).getD 1)).map label

def left (entry : Nat) := entry % 512
def right (entry : Nat) := (entry >>> 9) % 512
def reasons (entry : Nat) := unpack 16 (entry >>> 18)

def verified (entry : Nat) := W40PairCheck.checked (cube (left entry)) (cube (right entry)) (reasons entry)

def b0 : List Nat := [0x5928a2e862e801e0f,0x516754cf4daee2e8c1d694a9113a527c108a199c201d600b201992805257da1be2e862e81a581a541a58509562e88340f]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem h0 : b0.all verified = true := by decide +kernel
def records : List Nat := b0
set_option maxRecDepth 16384 in
theorem certified : records.all verified = true := by
  exact h0
theorem result {entry : Nat} (he : entry ∈ records) (h : Coloring) (hp : Packet h)
    (hu : UnitsHold h fixedUnits) (hl : Holds h (cube (left entry)))
    (hr : Holds (mirror h) (cube (right entry))) : Outcome h :=
  W40PairCheck.outcome (List.all_eq_true.mp certified entry he) h hp hu hl hr
end W40PairPilot
#print axioms W40PairPilot.certified
#print axioms W40PairPilot.result
