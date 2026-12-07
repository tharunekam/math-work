module
public import Init

@[expose] public section

namespace Erdos28.MomentCertificate

structure Row where
  bin : Nat
  gap : Nat
  exponential : Nat
  contribution : Nat

def rows : List Row := [
  ⟨37, 633, 45, 129⟩,
  ⟨38, 1248, 50, 420⟩,
  ⟨39, 1824, 55, 765⟩,
  ⟨40, 2362, 61, 1075⟩,
  ⟨41, 2867, 67, 1348⟩,
  ⟨42, 3342, 74, 1540⟩,
  ⟨43, 3788, 82, 1650⟩,
  ⟨44, 4208, 91, 1692⟩,
  ⟨45, 4603, 100, 1708⟩,
  ⟨46, 4977, 111, 1653⟩,
  ⟨47, 5330, 122, 1594⟩,
  ⟨48, 5664, 135, 1494⟩,
  ⟨49, 5980, 149, 1387⟩,
  ⟨50, 6279, 165, 1264⟩,
  ⟨51, 6563, 182, 1148⟩,
  ⟨52, 6832, 201, 1032⟩,
  ⟨53, 7088, 222, 919⟩,
  ⟨54, 7331, 246, 809⟩,
  ⟨55, 7562, 271, 715⟩,
  ⟨56, 7782, 300, 623⟩,
  ⟨57, 7992, 331, 543⟩,
  ⟨58, 8191, 366, 470⟩,
  ⟨59, 8381, 405, 404⟩,
  ⟨60, 8563, 447, 348⟩,
  ⟨61, 8736, 494, 298⟩,
  ⟨62, 8901, 546, 254⟩,
  ⟨63, 9059, 603, 217⟩,
  ⟨64, 9210, 667, 184⟩,
  ⟨65, 9354, 737, 156⟩,
  ⟨66, 9492, 814, 132⟩,
  ⟨67, 9624, 900, 111⟩,
  ⟨68, 9750, 995, 93⟩,
  ⟨69, 9871, 1099, 78⟩,
  ⟨70, 9987, 1215, 66⟩,
  ⟨71, 10098, 1342, 55⟩,
  ⟨72, 10204, 1484, 46⟩,
  ⟨73, 10306, 1640, 38⟩,
  ⟨74, 10404, 1812, 32⟩,
  ⟨75, 10498, 2003, 27⟩,
  ⟨76, 10587, 2213, 22⟩,
  ⟨77, 10673, 2446, 18⟩,
  ⟨78, 10756, 2703, 15⟩,
  ⟨79, 10836, 2988, 13⟩
]

/-- Clear the denominators of the squared gap, exponential majorant and
weighted error estimates in the accompanying two-radius density proof. -/
def verifyRow (r : Row) : Bool :=
  let j := r.bin
  let numerator := 2501^2 * 500 * (8*j^2-20*j+225)^2
  let denominator := 1000000*157*j*(8*j^2)^2
  decide ((r.gap*denominator+100000*numerator)^2*11*(2*j+7)*1000000
       ≤ 2499^2*35*(100000*denominator)^2)
  && decide (11052^(j+1) ≤ r.exponential * 10000^(j+1))
  && decide (r.contribution * (r.exponential^2+24*r.exponential) ≤ r.gap^2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numericalCertificate :
    rows.map Row.bin = List.range' 37 43 ∧
    rows.all verifyRow = true ∧
    (rows.map Row.contribution).sum = 26585 ∧
    24000 < (rows.map Row.contribution).sum := by decide

#print axioms numericalCertificate
end Erdos28.MomentCertificate
