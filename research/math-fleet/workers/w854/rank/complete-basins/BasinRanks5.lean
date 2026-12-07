import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_171 : List (ℕ × ℕ) := [(10347,5197460),(10355,5197462),(171260,5214927),(171269,5214930)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_171 : PLift (W854.SingleRank18.Checked 44826624 5196331 offsets0_171) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89673942 : Nat.primeCounting' 89673942 = 5199261 :=
  W854.SingleRank18.point 10347 5197460 W854.SingleRank18.boundary171 checked0_171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89673959 : Nat.primeCounting' 89673959 = 5199263 :=
  W854.SingleRank18.point 10355 5197462 W854.SingleRank18.boundary171 checked0_171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89995769 : Nat.primeCounting' 89995769 = 5216728 :=
  W854.SingleRank18.point 171260 5214927 W854.SingleRank18.boundary171 checked0_171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89995786 : Nat.primeCounting' 89995786 = 5216731 :=
  W854.SingleRank18.point 171269 5214930 W854.SingleRank18.boundary171 checked0_171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_172 : List (ℕ × ℕ) := [(57586,5231230),(57594,5231234),(196170,5246404),(196178,5246406)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_172 : PLift (W854.SingleRank18.Checked 45088768 5224935 offsets0_172) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90292708 : Nat.primeCounting' 90292708 = 5233031 :=
  W854.SingleRank18.point 57586 5231230 W854.SingleRank18.boundary172 checked0_172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90292725 : Nat.primeCounting' 90292725 = 5233035 :=
  W854.SingleRank18.point 57594 5231234 W854.SingleRank18.boundary172 checked0_172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90569876 : Nat.primeCounting' 90569876 = 5248205 :=
  W854.SingleRank18.point 196170 5246404 W854.SingleRank18.boundary172 checked0_172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90569893 : Nat.primeCounting' 90569893 = 5248207 :=
  W854.SingleRank18.point 196178 5246406 W854.SingleRank18.boundary172 checked0_172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_173 : List (ℕ × ℕ) := [(63005,5260468),(63013,5260469),(182540,5273511),(182549,5273513)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_173 : PLift (W854.SingleRank18.Checked 45350912 5253570 offsets0_173) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90827834 : Nat.primeCounting' 90827834 = 5262269 :=
  W854.SingleRank18.point 63005 5260468 W854.SingleRank18.boundary173 checked0_173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90827851 : Nat.primeCounting' 90827851 = 5262270 :=
  W854.SingleRank18.point 63013 5260469 W854.SingleRank18.boundary173 checked0_173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91066905 : Nat.primeCounting' 91066905 = 5275312 :=
  W854.SingleRank18.point 182540 5273511 W854.SingleRank18.boundary173 checked0_173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91066922 : Nat.primeCounting' 91066922 = 5275314 :=
  W854.SingleRank18.point 182549 5273513 W854.SingleRank18.boundary173 checked0_173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_174 : List (ℕ × ℕ) := [(31270,5285686),(31279,5285688),(134758,5296953),(134766,5296954),(230519,5307411),(230527,5307412)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_174 : PLift (W854.SingleRank18.Checked 45613056 5282235 offsets0_174) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91288653 : Nat.primeCounting' 91288653 = 5287487 :=
  W854.SingleRank18.point 31270 5285686 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91288670 : Nat.primeCounting' 91288670 = 5287489 :=
  W854.SingleRank18.point 31279 5285688 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91495628 : Nat.primeCounting' 91495628 = 5298754 :=
  W854.SingleRank18.point 134758 5296953 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91495645 : Nat.primeCounting' 91495645 = 5298755 :=
  W854.SingleRank18.point 134766 5296954 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91687150 : Nat.primeCounting' 91687150 = 5309212 :=
  W854.SingleRank18.point 230519 5307411 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91687167 : Nat.primeCounting' 91687167 = 5309213 :=
  W854.SingleRank18.point 230527 5307412 W854.SingleRank18.boundary174 checked0_174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_175 : List (ℕ × ℕ) := [(57268,5317028),(57276,5317029),(139012,5325945),(139021,5325947),(156131,5327831),(156140,5327832),(214815,5334235),(214824,5334237)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_175 : PLift (W854.SingleRank18.Checked 45875200 5310880 offsets0_175) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91864936 : Nat.primeCounting' 91864936 = 5318829 :=
  W854.SingleRank18.point 57268 5317028 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91864953 : Nat.primeCounting' 91864953 = 5318830 :=
  W854.SingleRank18.point 57276 5317029 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92028425 : Nat.primeCounting' 92028425 = 5327746 :=
  W854.SingleRank18.point 139012 5325945 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92028442 : Nat.primeCounting' 92028442 = 5327748 :=
  W854.SingleRank18.point 139021 5325947 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92062663 : Nat.primeCounting' 92062663 = 5329632 :=
  W854.SingleRank18.point 156131 5327831 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92062681 : Nat.primeCounting' 92062681 = 5329633 :=
  W854.SingleRank18.point 156140 5327832 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92180031 : Nat.primeCounting' 92180031 = 5336036 :=
  W854.SingleRank18.point 214815 5334235 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92180048 : Nat.primeCounting' 92180048 = 5336038 :=
  W854.SingleRank18.point 214824 5334237 W854.SingleRank18.boundary175 checked0_175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_176 : List (ℕ × ℕ) := [(23128,5341893),(23136,5341894),(88221,5348996),(88229,5348998),(148596,5355583),(148605,5355586),(160633,5356837),(160643,5356839),(204586,5361672),(204594,5361673),(256342,5367353),(256351,5367354)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_176 : PLift (W854.SingleRank18.Checked 46137344 5339395 offsets0_176) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92320944 : Nat.primeCounting' 92320944 = 5343694 :=
  W854.SingleRank18.point 23128 5341893 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92320961 : Nat.primeCounting' 92320961 = 5343695 :=
  W854.SingleRank18.point 23136 5341894 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92451130 : Nat.primeCounting' 92451130 = 5350797 :=
  W854.SingleRank18.point 88221 5348996 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92451147 : Nat.primeCounting' 92451147 = 5350799 :=
  W854.SingleRank18.point 88229 5348998 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92571881 : Nat.primeCounting' 92571881 = 5357384 :=
  W854.SingleRank18.point 148596 5355583 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92571898 : Nat.primeCounting' 92571898 = 5357387 :=
  W854.SingleRank18.point 148605 5355586 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92595955 : Nat.primeCounting' 92595955 = 5358638 :=
  W854.SingleRank18.point 160633 5356837 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92595974 : Nat.primeCounting' 92595974 = 5358640 :=
  W854.SingleRank18.point 160643 5356839 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92683860 : Nat.primeCounting' 92683860 = 5363473 :=
  W854.SingleRank18.point 204586 5361672 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92683877 : Nat.primeCounting' 92683877 = 5363474 :=
  W854.SingleRank18.point 204594 5361673 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92787373 : Nat.primeCounting' 92787373 = 5369154 :=
  W854.SingleRank18.point 256342 5367353 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92787390 : Nat.primeCounting' 92787390 = 5369155 :=
  W854.SingleRank18.point 256351 5367354 W854.SingleRank18.boundary176 checked0_176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_177 : List (ℕ × ℕ) := [(42487,5372623),(42495,5372624),(87282,5377500),(87290,5377502),(128745,5381919),(128753,5381921),(166298,5386005),(166306,5386006),(201029,5389833),(201037,5389834),(233567,5393351),(233575,5393353)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_177 : PLift (W854.SingleRank18.Checked 46399488 5367981 offsets0_177) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92883950 : Nat.primeCounting' 92883950 = 5374424 :=
  W854.SingleRank18.point 42487 5372623 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92883967 : Nat.primeCounting' 92883967 = 5374425 :=
  W854.SingleRank18.point 42495 5372624 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92973540 : Nat.primeCounting' 92973540 = 5379301 :=
  W854.SingleRank18.point 87282 5377500 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92973557 : Nat.primeCounting' 92973557 = 5379303 :=
  W854.SingleRank18.point 87290 5377502 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93056466 : Nat.primeCounting' 93056466 = 5383720 :=
  W854.SingleRank18.point 128745 5381919 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93056483 : Nat.primeCounting' 93056483 = 5383722 :=
  W854.SingleRank18.point 128753 5381921 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93131572 : Nat.primeCounting' 93131572 = 5387806 :=
  W854.SingleRank18.point 166298 5386005 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93131589 : Nat.primeCounting' 93131589 = 5387807 :=
  W854.SingleRank18.point 166306 5386006 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93201034 : Nat.primeCounting' 93201034 = 5391634 :=
  W854.SingleRank18.point 201029 5389833 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93201051 : Nat.primeCounting' 93201051 = 5391635 :=
  W854.SingleRank18.point 201037 5389834 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93266110 : Nat.primeCounting' 93266110 = 5395152 :=
  W854.SingleRank18.point 233567 5393351 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93266127 : Nat.primeCounting' 93266127 = 5395154 :=
  W854.SingleRank18.point 233575 5393353 W854.SingleRank18.boundary177 checked0_177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_178 : List (ℕ × ℕ) := [(1334,5396596),(1343,5396598),(28908,5399664),(28917,5399666),(54986,5402469),(54995,5402473),(78846,5405101),(78854,5405103),(101209,5407544),(101218,5407546),(121966,5409763),(121975,5409765),(140828,5411798),(140836,5411799),(158125,5413687),(158134,5413691),(174190,5415437),(174199,5415440),(189065,5417022),(189074,5417024),(202538,5418492),(202546,5418494),(215033,5419859),(215041,5419860),(226644,5421119),(226652,5421121),(237354,5422250),(237362,5422252),(246967,5423337),(246976,5423338),(256207,5424346),(256215,5424348)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_178 : PLift (W854.SingleRank18.Checked 46661632 5396443 offsets0_178) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93325933 : Nat.primeCounting' 93325933 = 5398397 :=
  W854.SingleRank18.point 1334 5396596 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93325950 : Nat.primeCounting' 93325950 = 5398399 :=
  W854.SingleRank18.point 1343 5396598 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93381081 : Nat.primeCounting' 93381081 = 5401465 :=
  W854.SingleRank18.point 28908 5399664 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93381098 : Nat.primeCounting' 93381098 = 5401467 :=
  W854.SingleRank18.point 28917 5399666 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93433237 : Nat.primeCounting' 93433237 = 5404270 :=
  W854.SingleRank18.point 54986 5402469 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93433254 : Nat.primeCounting' 93433254 = 5404274 :=
  W854.SingleRank18.point 54995 5402473 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93480956 : Nat.primeCounting' 93480956 = 5406902 :=
  W854.SingleRank18.point 78846 5405101 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93480973 : Nat.primeCounting' 93480973 = 5406904 :=
  W854.SingleRank18.point 78854 5405103 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93525683 : Nat.primeCounting' 93525683 = 5409345 :=
  W854.SingleRank18.point 101209 5407544 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93525700 : Nat.primeCounting' 93525700 = 5409347 :=
  W854.SingleRank18.point 101218 5407546 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93567197 : Nat.primeCounting' 93567197 = 5411564 :=
  W854.SingleRank18.point 121966 5409763 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93567214 : Nat.primeCounting' 93567214 = 5411566 :=
  W854.SingleRank18.point 121975 5409765 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93604920 : Nat.primeCounting' 93604920 = 5413599 :=
  W854.SingleRank18.point 140828 5411798 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93604937 : Nat.primeCounting' 93604937 = 5413600 :=
  W854.SingleRank18.point 140836 5411799 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93639515 : Nat.primeCounting' 93639515 = 5415488 :=
  W854.SingleRank18.point 158125 5413687 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93639532 : Nat.primeCounting' 93639532 = 5415492 :=
  W854.SingleRank18.point 158134 5413691 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93671645 : Nat.primeCounting' 93671645 = 5417238 :=
  W854.SingleRank18.point 174190 5415437 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93671662 : Nat.primeCounting' 93671662 = 5417241 :=
  W854.SingleRank18.point 174199 5415440 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93701395 : Nat.primeCounting' 93701395 = 5418823 :=
  W854.SingleRank18.point 189065 5417022 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93701412 : Nat.primeCounting' 93701412 = 5418825 :=
  W854.SingleRank18.point 189074 5417024 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93728340 : Nat.primeCounting' 93728340 = 5420293 :=
  W854.SingleRank18.point 202538 5418492 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93728357 : Nat.primeCounting' 93728357 = 5420295 :=
  W854.SingleRank18.point 202546 5418494 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93753330 : Nat.primeCounting' 93753330 = 5421660 :=
  W854.SingleRank18.point 215033 5419859 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93753347 : Nat.primeCounting' 93753347 = 5421661 :=
  W854.SingleRank18.point 215041 5419860 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93776552 : Nat.primeCounting' 93776552 = 5422920 :=
  W854.SingleRank18.point 226644 5421119 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93776569 : Nat.primeCounting' 93776569 = 5422922 :=
  W854.SingleRank18.point 226652 5421121 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93797972 : Nat.primeCounting' 93797972 = 5424051 :=
  W854.SingleRank18.point 237354 5422250 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93797989 : Nat.primeCounting' 93797989 = 5424053 :=
  W854.SingleRank18.point 237362 5422252 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93817199 : Nat.primeCounting' 93817199 = 5425138 :=
  W854.SingleRank18.point 246967 5423337 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93817216 : Nat.primeCounting' 93817216 = 5425139 :=
  W854.SingleRank18.point 246976 5423338 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93835678 : Nat.primeCounting' 93835678 = 5426147 :=
  W854.SingleRank18.point 256207 5424346 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93835695 : Nat.primeCounting' 93835695 = 5426149 :=
  W854.SingleRank18.point 256215 5424348 W854.SingleRank18.boundary178 checked0_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_179 : List (ℕ × ℕ) := [(2648,5425273),(2656,5425276),(10536,5426132),(10544,5426135),(17820,5426934),(17829,5426935),(24637,5427689),(24646,5427691),(31063,5428404),(31072,5428405),(37132,5429073),(37141,5429075),(42827,5429707),(42836,5429710),(48216,5430280),(48225,5430282),(53078,5430785),(53087,5430787),(57371,5431273),(57379,5431274),(61519,5431728),(61527,5431729),(65386,5432130),(65395,5432133),(68812,5432499),(68820,5432501),(71940,5432843),(71948,5432844),(74864,5433155),(74872,5433156),(77516,5433456),(77524,5433458),(80083,5433736),(80091,5433738),(82454,5433992),(82463,5433993),(84630,5434224),(84639,5434226),(86611,5434449),(86619,5434450),(88515,5434679),(88523,5434681),(90478,5434902),(90487,5434903),(92365,5435119),(92374,5435121),(94210,5435329),(94218,5435331),(96003,5435516),(96012,5435517),(97584,5435687),(97593,5435689),(99038,5435841),(99046,5435843),(100347,5435985),(100355,5435987),(101579,5436112),(101588,5436114),(102659,5436236),(102667,5436237),(103704,5436348),(103713,5436350),(104665,5436457),(104673,5436458),(105583,5436560),(105591,5436561),(106458,5436667),(106467,5436668),(107368,5436772),(107376,5436774),(108260,5436874),(108269,5436875),(109127,5436963),(109136,5436965),(109884,5437046),(109892,5437048),(110589,5437129),(110598,5437131),(111295,5437206),(111303,5437210),(111949,5437277),(111958,5437279),(112553,5437337),(112561,5437338),(113063,5437400),(113071,5437402),(113607,5437460),(113615,5437463),(114117,5437509),(114125,5437511),(114533,5437553),(114542,5437555),(114907,5437600),(114916,5437602),(115298,5437647),(115307,5437648),(115698,5437684),(115706,5437686),(116021,5437721),(116029,5437723),(116335,5437756),(116344,5437757),(116624,5437791),(116633,5437792),(116922,5437829),(116930,5437832),(117253,5437863),(117262,5437864),(117534,5437888),(117542,5437889),(117746,5437912),(117755,5437913),(117950,5437927),(117959,5437928),(118078,5437940),(118086,5437942),(118188,5437953),(118197,5437954),(118299,5437963),(118307,5437965),(118392,5437975),(118401,5437976),(118486,5437982),(118494,5437983),(118545,5437986),(118554,5437987),(118579,5437989),(118588,5437990),(118605,5437991),(118613,5437992),(118622,5437992),(118630,5437994),(118639,5437995),(118647,5437995),(118656,5437997),(118664,5437998),(118673,5438000),(118681,5438001),(118690,5438002),(118707,5438005),(118715,5438006),(118741,5438007),(118749,5438008),(118758,5438010),(118766,5438013),(118792,5438014),(118800,5438017),(118826,5438018),(118834,5438020),(118860,5438020),(118868,5438021),(118877,5438023),(118885,5438025),(118894,5438026),(118911,5438026),(118919,5438027),(118928,5438028),(118936,5438029),(118945,5438029)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_179 : PLift (W854.SingleRank18.Checked 46923776 5424986 offsets0_179) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93852848 : Nat.primeCounting' 93852848 = 5427074 :=
  W854.SingleRank18.point 2648 5425273 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93852865 : Nat.primeCounting' 93852865 = 5427077 :=
  W854.SingleRank18.point 2656 5425276 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93868624 : Nat.primeCounting' 93868624 = 5427933 :=
  W854.SingleRank18.point 10536 5426132 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93868641 : Nat.primeCounting' 93868641 = 5427936 :=
  W854.SingleRank18.point 10544 5426135 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93883193 : Nat.primeCounting' 93883193 = 5428735 :=
  W854.SingleRank18.point 17820 5426934 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93883210 : Nat.primeCounting' 93883210 = 5428736 :=
  W854.SingleRank18.point 17829 5426935 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93896827 : Nat.primeCounting' 93896827 = 5429490 :=
  W854.SingleRank18.point 24637 5427689 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93896844 : Nat.primeCounting' 93896844 = 5429492 :=
  W854.SingleRank18.point 24646 5427691 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93909679 : Nat.primeCounting' 93909679 = 5430205 :=
  W854.SingleRank18.point 31063 5428404 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93909696 : Nat.primeCounting' 93909696 = 5430206 :=
  W854.SingleRank18.point 31072 5428405 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93921817 : Nat.primeCounting' 93921817 = 5430874 :=
  W854.SingleRank18.point 37132 5429073 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93921834 : Nat.primeCounting' 93921834 = 5430876 :=
  W854.SingleRank18.point 37141 5429075 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93933207 : Nat.primeCounting' 93933207 = 5431508 :=
  W854.SingleRank18.point 42827 5429707 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93933224 : Nat.primeCounting' 93933224 = 5431511 :=
  W854.SingleRank18.point 42836 5429710 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93943985 : Nat.primeCounting' 93943985 = 5432081 :=
  W854.SingleRank18.point 48216 5430280 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93944002 : Nat.primeCounting' 93944002 = 5432083 :=
  W854.SingleRank18.point 48225 5430282 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93953709 : Nat.primeCounting' 93953709 = 5432586 :=
  W854.SingleRank18.point 53078 5430785 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93953726 : Nat.primeCounting' 93953726 = 5432588 :=
  W854.SingleRank18.point 53087 5430787 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93962294 : Nat.primeCounting' 93962294 = 5433074 :=
  W854.SingleRank18.point 57371 5431273 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93962311 : Nat.primeCounting' 93962311 = 5433075 :=
  W854.SingleRank18.point 57379 5431274 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93970590 : Nat.primeCounting' 93970590 = 5433529 :=
  W854.SingleRank18.point 61519 5431728 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93970607 : Nat.primeCounting' 93970607 = 5433530 :=
  W854.SingleRank18.point 61527 5431729 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93978325 : Nat.primeCounting' 93978325 = 5433931 :=
  W854.SingleRank18.point 65386 5432130 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93978342 : Nat.primeCounting' 93978342 = 5433934 :=
  W854.SingleRank18.point 65395 5432133 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93985176 : Nat.primeCounting' 93985176 = 5434300 :=
  W854.SingleRank18.point 68812 5432499 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93985193 : Nat.primeCounting' 93985193 = 5434302 :=
  W854.SingleRank18.point 68820 5432501 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93991432 : Nat.primeCounting' 93991432 = 5434644 :=
  W854.SingleRank18.point 71940 5432843 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93991449 : Nat.primeCounting' 93991449 = 5434645 :=
  W854.SingleRank18.point 71948 5432844 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93997280 : Nat.primeCounting' 93997280 = 5434956 :=
  W854.SingleRank18.point 74864 5433155 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93997297 : Nat.primeCounting' 93997297 = 5434957 :=
  W854.SingleRank18.point 74872 5433156 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94002584 : Nat.primeCounting' 94002584 = 5435257 :=
  W854.SingleRank18.point 77516 5433456 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94002601 : Nat.primeCounting' 94002601 = 5435259 :=
  W854.SingleRank18.point 77524 5433458 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94007718 : Nat.primeCounting' 94007718 = 5435537 :=
  W854.SingleRank18.point 80083 5433736 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94007735 : Nat.primeCounting' 94007735 = 5435539 :=
  W854.SingleRank18.point 80091 5433738 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94012461 : Nat.primeCounting' 94012461 = 5435793 :=
  W854.SingleRank18.point 82454 5433992 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94012478 : Nat.primeCounting' 94012478 = 5435794 :=
  W854.SingleRank18.point 82463 5433993 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94016813 : Nat.primeCounting' 94016813 = 5436025 :=
  W854.SingleRank18.point 84630 5434224 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94016830 : Nat.primeCounting' 94016830 = 5436027 :=
  W854.SingleRank18.point 84639 5434226 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94020774 : Nat.primeCounting' 94020774 = 5436250 :=
  W854.SingleRank18.point 86611 5434449 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94020791 : Nat.primeCounting' 94020791 = 5436251 :=
  W854.SingleRank18.point 86619 5434450 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94024582 : Nat.primeCounting' 94024582 = 5436480 :=
  W854.SingleRank18.point 88515 5434679 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94024599 : Nat.primeCounting' 94024599 = 5436482 :=
  W854.SingleRank18.point 88523 5434681 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94028509 : Nat.primeCounting' 94028509 = 5436703 :=
  W854.SingleRank18.point 90478 5434902 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94028526 : Nat.primeCounting' 94028526 = 5436704 :=
  W854.SingleRank18.point 90487 5434903 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94032283 : Nat.primeCounting' 94032283 = 5436920 :=
  W854.SingleRank18.point 92365 5435119 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94032300 : Nat.primeCounting' 94032300 = 5436922 :=
  W854.SingleRank18.point 92374 5435121 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94035972 : Nat.primeCounting' 94035972 = 5437130 :=
  W854.SingleRank18.point 94210 5435329 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94035989 : Nat.primeCounting' 94035989 = 5437132 :=
  W854.SingleRank18.point 94218 5435331 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94039559 : Nat.primeCounting' 94039559 = 5437317 :=
  W854.SingleRank18.point 96003 5435516 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94039576 : Nat.primeCounting' 94039576 = 5437318 :=
  W854.SingleRank18.point 96012 5435517 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94042721 : Nat.primeCounting' 94042721 = 5437488 :=
  W854.SingleRank18.point 97584 5435687 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94042738 : Nat.primeCounting' 94042738 = 5437490 :=
  W854.SingleRank18.point 97593 5435689 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94045628 : Nat.primeCounting' 94045628 = 5437642 :=
  W854.SingleRank18.point 99038 5435841 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94045645 : Nat.primeCounting' 94045645 = 5437644 :=
  W854.SingleRank18.point 99046 5435843 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94048246 : Nat.primeCounting' 94048246 = 5437786 :=
  W854.SingleRank18.point 100347 5435985 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94048263 : Nat.primeCounting' 94048263 = 5437788 :=
  W854.SingleRank18.point 100355 5435987 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94050711 : Nat.primeCounting' 94050711 = 5437913 :=
  W854.SingleRank18.point 101579 5436112 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94050728 : Nat.primeCounting' 94050728 = 5437915 :=
  W854.SingleRank18.point 101588 5436114 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94052870 : Nat.primeCounting' 94052870 = 5438037 :=
  W854.SingleRank18.point 102659 5436236 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94052887 : Nat.primeCounting' 94052887 = 5438038 :=
  W854.SingleRank18.point 102667 5436237 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94054961 : Nat.primeCounting' 94054961 = 5438149 :=
  W854.SingleRank18.point 103704 5436348 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94054978 : Nat.primeCounting' 94054978 = 5438151 :=
  W854.SingleRank18.point 103713 5436350 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94056882 : Nat.primeCounting' 94056882 = 5438258 :=
  W854.SingleRank18.point 104665 5436457 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94056899 : Nat.primeCounting' 94056899 = 5438259 :=
  W854.SingleRank18.point 104673 5436458 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94058718 : Nat.primeCounting' 94058718 = 5438361 :=
  W854.SingleRank18.point 105583 5436560 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94058735 : Nat.primeCounting' 94058735 = 5438362 :=
  W854.SingleRank18.point 105591 5436561 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94060469 : Nat.primeCounting' 94060469 = 5438468 :=
  W854.SingleRank18.point 106458 5436667 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94060486 : Nat.primeCounting' 94060486 = 5438469 :=
  W854.SingleRank18.point 106467 5436668 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94062288 : Nat.primeCounting' 94062288 = 5438573 :=
  W854.SingleRank18.point 107368 5436772 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94062305 : Nat.primeCounting' 94062305 = 5438575 :=
  W854.SingleRank18.point 107376 5436774 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94064073 : Nat.primeCounting' 94064073 = 5438675 :=
  W854.SingleRank18.point 108260 5436874 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94064090 : Nat.primeCounting' 94064090 = 5438676 :=
  W854.SingleRank18.point 108269 5436875 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94065807 : Nat.primeCounting' 94065807 = 5438764 :=
  W854.SingleRank18.point 109127 5436963 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94065824 : Nat.primeCounting' 94065824 = 5438766 :=
  W854.SingleRank18.point 109136 5436965 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94067320 : Nat.primeCounting' 94067320 = 5438847 :=
  W854.SingleRank18.point 109884 5437046 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94067337 : Nat.primeCounting' 94067337 = 5438849 :=
  W854.SingleRank18.point 109892 5437048 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94068731 : Nat.primeCounting' 94068731 = 5438930 :=
  W854.SingleRank18.point 110589 5437129 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94068748 : Nat.primeCounting' 94068748 = 5438932 :=
  W854.SingleRank18.point 110598 5437131 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94070142 : Nat.primeCounting' 94070142 = 5439007 :=
  W854.SingleRank18.point 111295 5437206 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94070159 : Nat.primeCounting' 94070159 = 5439011 :=
  W854.SingleRank18.point 111303 5437210 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94071451 : Nat.primeCounting' 94071451 = 5439078 :=
  W854.SingleRank18.point 111949 5437277 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94071468 : Nat.primeCounting' 94071468 = 5439080 :=
  W854.SingleRank18.point 111958 5437279 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94072658 : Nat.primeCounting' 94072658 = 5439138 :=
  W854.SingleRank18.point 112553 5437337 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94072675 : Nat.primeCounting' 94072675 = 5439139 :=
  W854.SingleRank18.point 112561 5437338 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94073678 : Nat.primeCounting' 94073678 = 5439201 :=
  W854.SingleRank18.point 113063 5437400 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94073695 : Nat.primeCounting' 94073695 = 5439203 :=
  W854.SingleRank18.point 113071 5437402 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94074766 : Nat.primeCounting' 94074766 = 5439261 :=
  W854.SingleRank18.point 113607 5437460 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94074783 : Nat.primeCounting' 94074783 = 5439264 :=
  W854.SingleRank18.point 113615 5437463 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94075786 : Nat.primeCounting' 94075786 = 5439310 :=
  W854.SingleRank18.point 114117 5437509 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94075803 : Nat.primeCounting' 94075803 = 5439312 :=
  W854.SingleRank18.point 114125 5437511 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94076619 : Nat.primeCounting' 94076619 = 5439354 :=
  W854.SingleRank18.point 114533 5437553 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94076636 : Nat.primeCounting' 94076636 = 5439356 :=
  W854.SingleRank18.point 114542 5437555 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94077367 : Nat.primeCounting' 94077367 = 5439401 :=
  W854.SingleRank18.point 114907 5437600 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94077384 : Nat.primeCounting' 94077384 = 5439403 :=
  W854.SingleRank18.point 114916 5437602 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94078149 : Nat.primeCounting' 94078149 = 5439448 :=
  W854.SingleRank18.point 115298 5437647 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94078166 : Nat.primeCounting' 94078166 = 5439449 :=
  W854.SingleRank18.point 115307 5437648 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94078948 : Nat.primeCounting' 94078948 = 5439485 :=
  W854.SingleRank18.point 115698 5437684 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94078965 : Nat.primeCounting' 94078965 = 5439487 :=
  W854.SingleRank18.point 115706 5437686 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94079594 : Nat.primeCounting' 94079594 = 5439522 :=
  W854.SingleRank18.point 116021 5437721 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94079611 : Nat.primeCounting' 94079611 = 5439524 :=
  W854.SingleRank18.point 116029 5437723 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94080223 : Nat.primeCounting' 94080223 = 5439557 :=
  W854.SingleRank18.point 116335 5437756 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94080240 : Nat.primeCounting' 94080240 = 5439558 :=
  W854.SingleRank18.point 116344 5437757 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94080801 : Nat.primeCounting' 94080801 = 5439592 :=
  W854.SingleRank18.point 116624 5437791 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94080818 : Nat.primeCounting' 94080818 = 5439593 :=
  W854.SingleRank18.point 116633 5437792 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94081396 : Nat.primeCounting' 94081396 = 5439630 :=
  W854.SingleRank18.point 116922 5437829 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94081413 : Nat.primeCounting' 94081413 = 5439633 :=
  W854.SingleRank18.point 116930 5437832 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94082059 : Nat.primeCounting' 94082059 = 5439664 :=
  W854.SingleRank18.point 117253 5437863 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94082076 : Nat.primeCounting' 94082076 = 5439665 :=
  W854.SingleRank18.point 117262 5437864 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94082620 : Nat.primeCounting' 94082620 = 5439689 :=
  W854.SingleRank18.point 117534 5437888 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94082637 : Nat.primeCounting' 94082637 = 5439690 :=
  W854.SingleRank18.point 117542 5437889 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083045 : Nat.primeCounting' 94083045 = 5439713 :=
  W854.SingleRank18.point 117746 5437912 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083062 : Nat.primeCounting' 94083062 = 5439714 :=
  W854.SingleRank18.point 117755 5437913 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083453 : Nat.primeCounting' 94083453 = 5439728 :=
  W854.SingleRank18.point 117950 5437927 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083470 : Nat.primeCounting' 94083470 = 5439729 :=
  W854.SingleRank18.point 117959 5437928 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083708 : Nat.primeCounting' 94083708 = 5439741 :=
  W854.SingleRank18.point 118078 5437940 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083725 : Nat.primeCounting' 94083725 = 5439743 :=
  W854.SingleRank18.point 118086 5437942 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083929 : Nat.primeCounting' 94083929 = 5439754 :=
  W854.SingleRank18.point 118188 5437953 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94083946 : Nat.primeCounting' 94083946 = 5439755 :=
  W854.SingleRank18.point 118197 5437954 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084150 : Nat.primeCounting' 94084150 = 5439764 :=
  W854.SingleRank18.point 118299 5437963 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084167 : Nat.primeCounting' 94084167 = 5439766 :=
  W854.SingleRank18.point 118307 5437965 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084337 : Nat.primeCounting' 94084337 = 5439776 :=
  W854.SingleRank18.point 118392 5437975 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084354 : Nat.primeCounting' 94084354 = 5439777 :=
  W854.SingleRank18.point 118401 5437976 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084524 : Nat.primeCounting' 94084524 = 5439783 :=
  W854.SingleRank18.point 118486 5437982 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084541 : Nat.primeCounting' 94084541 = 5439784 :=
  W854.SingleRank18.point 118494 5437983 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084643 : Nat.primeCounting' 94084643 = 5439787 :=
  W854.SingleRank18.point 118545 5437986 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084660 : Nat.primeCounting' 94084660 = 5439788 :=
  W854.SingleRank18.point 118554 5437987 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084711 : Nat.primeCounting' 94084711 = 5439790 :=
  W854.SingleRank18.point 118579 5437989 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084728 : Nat.primeCounting' 94084728 = 5439791 :=
  W854.SingleRank18.point 118588 5437990 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084762 : Nat.primeCounting' 94084762 = 5439792 :=
  W854.SingleRank18.point 118605 5437991 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084779 : Nat.primeCounting' 94084779 = 5439793 :=
  W854.SingleRank18.point 118613 5437992 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084796 : Nat.primeCounting' 94084796 = 5439793 :=
  W854.SingleRank18.point 118622 5437992 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084813 : Nat.primeCounting' 94084813 = 5439795 :=
  W854.SingleRank18.point 118630 5437994 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084830 : Nat.primeCounting' 94084830 = 5439796 :=
  W854.SingleRank18.point 118639 5437995 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084847 : Nat.primeCounting' 94084847 = 5439796 :=
  W854.SingleRank18.point 118647 5437995 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084864 : Nat.primeCounting' 94084864 = 5439798 :=
  W854.SingleRank18.point 118656 5437997 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084881 : Nat.primeCounting' 94084881 = 5439799 :=
  W854.SingleRank18.point 118664 5437998 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084898 : Nat.primeCounting' 94084898 = 5439801 :=
  W854.SingleRank18.point 118673 5438000 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084915 : Nat.primeCounting' 94084915 = 5439802 :=
  W854.SingleRank18.point 118681 5438001 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084932 : Nat.primeCounting' 94084932 = 5439803 :=
  W854.SingleRank18.point 118690 5438002 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084966 : Nat.primeCounting' 94084966 = 5439806 :=
  W854.SingleRank18.point 118707 5438005 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94084983 : Nat.primeCounting' 94084983 = 5439807 :=
  W854.SingleRank18.point 118715 5438006 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085034 : Nat.primeCounting' 94085034 = 5439808 :=
  W854.SingleRank18.point 118741 5438007 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085051 : Nat.primeCounting' 94085051 = 5439809 :=
  W854.SingleRank18.point 118749 5438008 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085068 : Nat.primeCounting' 94085068 = 5439811 :=
  W854.SingleRank18.point 118758 5438010 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085085 : Nat.primeCounting' 94085085 = 5439814 :=
  W854.SingleRank18.point 118766 5438013 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085136 : Nat.primeCounting' 94085136 = 5439815 :=
  W854.SingleRank18.point 118792 5438014 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085153 : Nat.primeCounting' 94085153 = 5439818 :=
  W854.SingleRank18.point 118800 5438017 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085204 : Nat.primeCounting' 94085204 = 5439819 :=
  W854.SingleRank18.point 118826 5438018 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085221 : Nat.primeCounting' 94085221 = 5439821 :=
  W854.SingleRank18.point 118834 5438020 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085272 : Nat.primeCounting' 94085272 = 5439821 :=
  W854.SingleRank18.point 118860 5438020 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085289 : Nat.primeCounting' 94085289 = 5439822 :=
  W854.SingleRank18.point 118868 5438021 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085306 : Nat.primeCounting' 94085306 = 5439824 :=
  W854.SingleRank18.point 118877 5438023 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085323 : Nat.primeCounting' 94085323 = 5439826 :=
  W854.SingleRank18.point 118885 5438025 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085340 : Nat.primeCounting' 94085340 = 5439827 :=
  W854.SingleRank18.point 118894 5438026 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085374 : Nat.primeCounting' 94085374 = 5439827 :=
  W854.SingleRank18.point 118911 5438026 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085391 : Nat.primeCounting' 94085391 = 5439828 :=
  W854.SingleRank18.point 118919 5438027 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085408 : Nat.primeCounting' 94085408 = 5439829 :=
  W854.SingleRank18.point 118928 5438028 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085425 : Nat.primeCounting' 94085425 = 5439830 :=
  W854.SingleRank18.point 118936 5438029 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94085442 : Nat.primeCounting' 94085442 = 5439830 :=
  W854.SingleRank18.point 118945 5438029 W854.SingleRank18.boundary179 checked0_179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_188 : List (ℕ × ℕ) := [(148864,5698023),(148873,5698024)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_188 : PLift (W854.SingleRank18.Checked 49283072 5681951 offsets0_188) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98863873 : Nat.primeCounting' 98863873 = 5699824 :=
  W854.SingleRank18.point 148864 5698023 W854.SingleRank18.boundary188 checked0_188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98863891 : Nat.primeCounting' 98863891 = 5699825 :=
  W854.SingleRank18.point 148873 5698024 W854.SingleRank18.boundary188 checked0_188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_201 : List (ℕ × ℕ) := [(72720,6059440),(72729,6059441)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_201 : PLift (W854.SingleRank18.Checked 52690944 6051595 offsets0_201) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q105527329 : Nat.primeCounting' 105527329 = 6061241 :=
  W854.SingleRank18.point 72720 6059440 W854.SingleRank18.boundary201 checked0_201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q105527347 : Nat.primeCounting' 105527347 = 6061242 :=
  W854.SingleRank18.point 72729 6059441 W854.SingleRank18.boundary201 checked0_201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_202 : List (ℕ × ℕ) := [(80304,6088592),(80313,6088595)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_202 : PLift (W854.SingleRank18.Checked 52953088 6079928 offsets0_202) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q106066784 : Nat.primeCounting' 106066784 = 6090393 :=
  W854.SingleRank18.point 80304 6088592 W854.SingleRank18.boundary202 checked0_202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q106066803 : Nat.primeCounting' 106066803 = 6090396 :=
  W854.SingleRank18.point 80313 6088595 W854.SingleRank18.boundary202 checked0_202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_213 : List (ℕ × ℕ) := [(179745,6411062),(179754,6411063)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_213 : PLift (W854.SingleRank18.Checked 55836672 6391595 offsets0_213) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q112032835 : Nat.primeCounting' 112032835 = 6412863 :=
  W854.SingleRank18.point 179745 6411062 W854.SingleRank18.boundary213 checked0_213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q112032853 : Nat.primeCounting' 112032853 = 6412864 :=
  W854.SingleRank18.point 179754 6411063 W854.SingleRank18.boundary213 checked0_213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_225 : List (ℕ × ℕ) := [(198615,6751852),(198624,6751854)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_225 : PLift (W854.SingleRank18.Checked 58982400 6730562 offsets0_225) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q118362031 : Nat.primeCounting' 118362031 = 6753653 :=
  W854.SingleRank18.point 198615 6751852 W854.SingleRank18.boundary225 checked0_225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q118362049 : Nat.primeCounting' 118362049 = 6753655 :=
  W854.SingleRank18.point 198624 6751854 W854.SingleRank18.boundary225 checked0_225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_228 : List (ℕ × ℕ) := [(216242,6838237),(216251,6838239)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_228 : PLift (W854.SingleRank18.Checked 59768832 6814948 offsets0_228) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q119970148 : Nat.primeCounting' 119970148 = 6840038 :=
  W854.SingleRank18.point 216242 6838237 W854.SingleRank18.boundary228 checked0_228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q119970167 : Nat.primeCounting' 119970167 = 6840040 :=
  W854.SingleRank18.point 216251 6838239 W854.SingleRank18.boundary228 checked0_228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_237 : List (ℕ × ℕ) := [(120006,7081343),(120015,7081344)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_237 : PLift (W854.SingleRank18.Checked 62128128 7068429 offsets0_237) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124496269 : Nat.primeCounting' 124496269 = 7083144 :=
  W854.SingleRank18.point 120006 7081343 W854.SingleRank18.boundary237 checked0_237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q124496287 : Nat.primeCounting' 124496287 = 7083145 :=
  W854.SingleRank18.point 120015 7081344 W854.SingleRank18.boundary237 checked0_237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_248 : List (ℕ × ℕ) := [(201832,7399185),(201841,7399186)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_248 : PLift (W854.SingleRank18.Checked 65011712 7377613 offsets0_248) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q130427089 : Nat.primeCounting' 130427089 = 7400986 :=
  W854.SingleRank18.point 201832 7399185 W854.SingleRank18.boundary248 checked0_248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q130427107 : Nat.primeCounting' 130427107 = 7400987 :=
  W854.SingleRank18.point 201841 7399186 W854.SingleRank18.boundary248 checked0_248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_255 : List (ℕ × ℕ) := [(259981,7601513),(259991,7601515)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_255 : PLift (W854.SingleRank18.Checked 66846720 7573784 offsets0_255) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q134213403 : Nat.primeCounting' 134213403 = 7603314 :=
  W854.SingleRank18.point 259981 7601513 W854.SingleRank18.boundary255 checked0_255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q134213422 : Nat.primeCounting' 134213422 = 7603316 :=
  W854.SingleRank18.point 259991 7601515 W854.SingleRank18.boundary255 checked0_255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_259 : List (ℕ × ℕ) := [(178826,7704792),(178835,7704793)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_259 : PLift (W854.SingleRank18.Checked 67895296 7685773 offsets0_259) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136148245 : Nat.primeCounting' 136148245 = 7706593 :=
  W854.SingleRank18.point 178826 7704792 W854.SingleRank18.boundary259 checked0_259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q136148263 : Nat.primeCounting' 136148263 = 7706594 :=
  W854.SingleRank18.point 178835 7704793 W854.SingleRank18.boundary259 checked0_259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_270 : List (ℕ × ℕ) := [(45705,7998104),(45714,7998106)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_270 : PLift (W854.SingleRank18.Checked 70778880 7993223 offsets0_270) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q141649171 : Nat.primeCounting' 141649171 = 7999905 :=
  W854.SingleRank18.point 45705 7998104 W854.SingleRank18.boundary270 checked0_270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q141649189 : Nat.primeCounting' 141649189 = 7999907 :=
  W854.SingleRank18.point 45714 7998106 W854.SingleRank18.boundary270 checked0_270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_280 : List (ℕ × ℕ) := [(64073,8279444),(64082,8279447)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_280 : PLift (W854.SingleRank18.Checked 73400320 8272627 offsets0_280) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q146928787 : Nat.primeCounting' 146928787 = 8281245 :=
  W854.SingleRank18.point 64073 8279444 W854.SingleRank18.boundary280 checked0_280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q146928805 : Nat.primeCounting' 146928805 = 8281248 :=
  W854.SingleRank18.point 64082 8279447 W854.SingleRank18.boundary280 checked0_280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_283 : List (ℕ × ℕ) := [(171071,8374455),(171081,8374458)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_283 : PLift (W854.SingleRank18.Checked 74186752 8356239 offsets0_283) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q148715647 : Nat.primeCounting' 148715647 = 8376256 :=
  W854.SingleRank18.point 171071 8374455 W854.SingleRank18.boundary283 checked0_283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q148715666 : Nat.primeCounting' 148715666 = 8376259 :=
  W854.SingleRank18.point 171081 8374458 W854.SingleRank18.boundary283 checked0_283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_289 : List (ℕ × ℕ) := [(236846,8548271),(236855,8548272)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_289 : PLift (W854.SingleRank18.Checked 75759616 8523152 offsets0_289) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151992925 : Nat.primeCounting' 151992925 = 8550072 :=
  W854.SingleRank18.point 236846 8548271 W854.SingleRank18.boundary289 checked0_289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q151992943 : Nat.primeCounting' 151992943 = 8550073 :=
  W854.SingleRank18.point 236855 8548272 W854.SingleRank18.boundary289 checked0_289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_299 : List (ℕ × ℕ) := [(34840,8804945),(34849,8804946)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_299 : PLift (W854.SingleRank18.Checked 78381056 8801268 offsets0_299) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q156831793 : Nat.primeCounting' 156831793 = 8806746 :=
  W854.SingleRank18.point 34840 8804945 W854.SingleRank18.boundary299 checked0_299.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q156831811 : Nat.primeCounting' 156831811 = 8806747 :=
  W854.SingleRank18.point 34849 8804946 W854.SingleRank18.boundary299 checked0_299.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q156831811
