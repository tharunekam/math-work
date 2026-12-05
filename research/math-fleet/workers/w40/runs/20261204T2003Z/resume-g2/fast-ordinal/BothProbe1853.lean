import RankedRead
namespace W40BothProbe1853
open W40ProbeRules W40GuardedRows W40PairData W40Rules W40Reflection W40Coloring W40FullPairs
def ops : List Operation := [.units [35744,35747,14040,14045,6569,16938,16945,7095,7235,15009,17228,17229,17232,8924,10961,17257,18286,18888,17571,14312,18879,12880,12890,34936,35005,14584,35240,26790,34908,35002,35233,17077,17242,17362,34932,35044,35241,32674,12270,13424,32667,13452,21799,23801,25880,26594,32679,25633,27363,29634,32701,12162,27285,29573,32668,34461,29652,29661,32713,34430,17235,17236,17237,34479,34481,13796,26780,16440,17155,17408,26970,27401,12678,26959],.forced 2 [14641,26963,32639,29665,32630,32642],.units [27377],.forced 4 [14723,29605,29572,29592,19344,19347,32871,33009,32812,32934,32927,33033,29506,31564,29486,31542,29499,31609,14612],.units [27382,29514,29486,29499,14612,7317,33787,33750,33752,33760,19442,12752,34769,34857,34696]]
abbrev p := cube (left (record 1853))
abbrev q := cube (right (record 1853))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift ((evaluate (W40RankedRead.read (W40FastOrdinal.ruleAt true true)) ops (seed (given p q))).isNone = true) := ⟨by decide +kernel⟩
theorem target {h : Coloring} (a : Holds h p) (b : Holds (mirror h) q) : Target h := W40RankedRead.geometric (W40FastOrdinal.ruleAt true true) closed.down a b
end W40BothProbe1853
#print axioms W40BothProbe1853.target
