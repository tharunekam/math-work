import PCase39
import PackedDirect

namespace W40Certificate_n00039
open W40Coloring W40Rules W40Direct W40PackedDirect
def units : List W40Rules.Unit := [((6,7,8),false), ((7,8,9),false), ((5,6,7),true), ((8,9,10),true), ((12,13,14),true), ((10,11,12),true), ((0,1,2),false), ((5,7,8),false), ((8,9,12),false)]
def valid (x : Nat × Nat) := W40PackedDirect.rowValid units x.1 x.2
def g0 : List (Nat × Nat) := [(1074295312,5403177180),(1074295824,5403365642),(1074295856,10236383786),(1343011120,17820045954),(1343011136,17820496624),(269059920,16025568043),(269125456,16059130667),(269339488,18509104039)]
theorem g0v : g0.all valid = true := by decide +kernel
def g1 : List (Nat × Nat) := [(269260912,17032807355),(806135920,17200669633),(1343011440,18156975060),(1074571648,17184027634),(1343011200,17821561844),(1343011456,18157147134),(537774992,18509653031),(11088129,10738434052)]
theorem g1v : g1.all valid = true := by decide +kernel
def g2 : List (Nat × Nat) := [(11092225,12584017926),(7753985,13288718344),(7754241,13289357346),(7754497,13289898042),(7754753,13290348624),(8663569,9329746132),(9712145,9363300564),(8860177,10235740372)]
theorem g2v : g2.all valid = true := by decide +kernel
def g3 : List (Nat × Nat) := [(8864273,12081324246),(7754257,13289357528),(11039249,16040976604),(11108881,16947011806),(11109137,16947552502),(11109393,16948003084),(7754529,13289898380),(7754785,13290348962)]
theorem g3v : g3.all valid = true := by decide +kernel
def g4 : List (Nat × Nat) := [(11105329,16243302954),(15365169,16545301034),(13333553,16612418090),(11109425,16948003372),(15374385,17754432114),(15583537,18694201988),(15374401,17754432224),(16689217,18459149026)]
theorem g4v : g4.all valid = true := by decide +kernel
def g5 : List (Nat × Nat) := [(15583553,18694202098),(13347201,18157257714),(16689537,18459272178),(16702609,18795045934),(15584161,18694333498),(223551746,40344994271235),(223617282,47904505819139),(265625858,60412054573059)]
theorem g5v : g5.all valid = true := by decide +kernel
def g6 : List (Nat × Nat) := [(231428354,75812062785545),(231428610,75812063424547),(267211266,77049248903203),(231428866,75812063965243),(231429122,75812064415825),(231433474,75813272817767),(231433490,75813272817949),(231433506,75813272818105)]
theorem g6v : g6.all valid = true := by decide +kernel
def g7 : List (Nat × Nat) := [(231433522,75813272818237),(231433538,75813272818347),(266122834,76778164613921),(267236946,77053143192353),(231311202,73615592371059),(1544,4785294),(25859,4780134),(6496518,80339763286019)]
theorem g7v : g7.all valid = true := by decide +kernel
def g8 : List (Nat × Nat) := [(6562054,80340132392963),(1799,4801682),(467205,19680579587),(475397,19680768007),(475653,19681407009),(484612,19649364070),(2055,4834458),(536837,19814903813)]
theorem g8v : g8.all valid = true := by decide +kernel
def g9 : List (Nat × Nat) := [(541188,19782074400),(2839,5391650),(2840,5408038),(750100,22064021724),(758549,22098227449),(758805,22098678031),(46355,5402918),(12158742,90795428000067)]
theorem g9v : g9.all valid = true := by decide +kernel
def g10 : List (Nat × Nat) := [(1831,5686634),(475941,23305826699),(484644,23273243064),(2855,5817738),(2856,5834126),(746276,23809327502),(746532,23809778084),(759845,23844573679)]
theorem g10v : g10.all valid = true := by decide +kernel
def g11 : List (Nat × Nat) := [(46371,5829058),(12153894,97941547987367),(12219430,97941715767719),(12157990,97942252687785),(12158758,97942253580767),(3368,5899678),(54563,5894598),(14381862,99041428279697)]
theorem g11v : g11.all valid = true := by decide +kernel
def g12 : List (Nat × Nat) := [(14382118,99041428730279),(14447654,99041529401767),(14464806,99043275305445),(2871,6211050),(2872,6227438),(750644,25420456490),(759861,25455186547),(764213,25455350401)]
theorem g12v : g12.all valid = true := by decide +kernel
def g13 : List (Nat × Nat) := [(46387,6222406),(12158006,104539322454573),(12223542,104539490234925),(12227638,104539993600559),(12158774,104539323347555),(3127,6243826),(816180,25554682410),(824373,25588347439)]
theorem g13v : g13.all valid = true := by decide +kernel
def g14 : List (Nat × Nat) := [(833332,25555755624),(825397,25589412467),(3384,6292990),(54579,6287946),(14464566,105640344842841),(2888,6587974),(46403,6582964),(12158790,110586637300433)]
theorem g14v : g14.all valid = true := by decide +kernel
def g15 : List (Nat × Nat) := [(3400,6653526),(54595,6648504),(14464582,111687658795719),(2904,6915734),(46675,6910752),(12158806,116084195439403),(3160,6948510),(52051,6943582)]
theorem g15v : g15.all valid = true := by decide +kernel
def g16 : List (Nat × Nat) := [(13207382,116633984807723),(3672,7014062),(60755,7009132),(15370070,117733731324715),(15374166,117734234690349),(3928,7046838),(64851,7041902),(16688982,118284695221039)]
theorem g16v : g16.all valid = true := by decide +kernel
def g17 : List (Nat × Nat) := [(3176,7243494),(52067,7238566),(13207398,121581787132787),(3191,7489314),(825461,30689686459),(833908,30656324554),(3703,7554866),(960629,30958179261)]
theorem g17v : g17.all valid = true := by decide +kernel
def g18 : List (Nat × Nat) := [(960885,30958302153),(973684,30924948448),(3959,7587642),(1043061,31092691931),(1039476,31059198950),(3991,8013730),(1043093,32837522467),(1039508,32804029486)]
theorem g18v : g18.all valid = true := by decide +kernel
def g19 : List (Nat × Nat) := [(34665,882),(39033,954),(268465753,793),(268478857,1011),(268496329,1115),(268487593,1083),(8457,2),(34649,810)]
theorem g19v : g19.all valid = true := by decide +kernel
def g20 : List (Nat × Nat) := [(51593,1014)]
theorem g20v : g20.all valid = true := by decide +kernel
theorem append_checked {a b : List (Nat × Nat)} (h : a.all valid = true) (k : b.all valid = true) : (a ++ b).all valid = true := by simp only [List.all_append, h, k, Bool.and_self]
def table := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem all_valid : table.all valid = true := by
  exact append_checked (a := g0) (b := g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g0v (append_checked (a := g1) (b := g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g1v (append_checked (a := g2) (b := g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g2v (append_checked (a := g3) (b := g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g3v (append_checked (a := g4) (b := g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g4v (append_checked (a := g5) (b := g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g5v (append_checked (a := g6) (b := g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g6v (append_checked (a := g7) (b := g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g7v (append_checked (a := g8) (b := g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g8v (append_checked (a := g9) (b := g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g9v (append_checked (a := g10) (b := g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g10v (append_checked (a := g11) (b := g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g11v (append_checked (a := g12) (b := g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g12v (append_checked (a := g13) (b := g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g13v (append_checked (a := g14) (b := g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20) g14v (append_checked (a := g15) (b := g16 ++ g17 ++ g18 ++ g19 ++ g20) g15v (append_checked (a := g16) (b := g17 ++ g18 ++ g19 ++ g20) g16v (append_checked (a := g17) (b := g18 ++ g19 ++ g20) g17v (append_checked (a := g18) (b := g19 ++ g20) g18v (append_checked (a := g19) (b := g20) g19v (g20v))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem actual : table.map (fun x => wireClause x.2) = W40PackedBoardCase.formula := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem outcome (h : Coloring) (hp : Packet h)
    (h67 : h 6 7 8 = false)
    (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true)
    (hr : h 8 9 10 = true)
    (s0 : h 12 13 14 = true)
    (s1 : h 10 11 12 = true)
    (s2 : h 0 1 2 = false)
    (s3 : h 5 7 8 = false)
    (s4 : h 8 9 12 = false)
    : Outcome h := by
  apply Classical.byContradiction
  intro hn
  have hu : UnitsHold h units := by
    intro u hu
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h67
    · exact h78
    · exact hl
    · exact hr
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
  apply W40PackedBoardCase.refuted (W40PackedDirect.valuation h)
  intro clause hc
  rw [← actual] at hc
  obtain ⟨pair, hpq, rfl⟩ := List.mem_map.mp hc
  exact W40PackedDirect.row_sound hp hn hu (List.all_eq_true.mp all_valid pair hpq)
end W40Certificate_n00039
#print axioms W40Certificate_n00039.outcome
