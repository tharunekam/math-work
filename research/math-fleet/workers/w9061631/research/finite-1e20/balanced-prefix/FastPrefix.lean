import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000
namespace SierpinskiBitmapRange17
def fastBit (m i : Nat) : Bool := decide (m / 2^i % 2 = 1)

def stride : Nat := 7131954555180

def headMasks : List (Nat × Nat) := [(23,82),(43,340796454),(29,6588774),(19,3206),(47,1241303925602)]

def walk (leaf : Nat → Bool) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _m, r => leaf r
  | (q,mask)::rest,m,r => (List.range q).all (fun t =>
      let r' := r+m*t
      if fastBit mask (r'%q) then walk leaf rest (m*q) r' else true)

def prefixMod : Nat := 7986511260

def prefixMasks := headMasks.take 3

def restMasks := headMasks.drop 3

private def fusedPart0 : List Nat := [1,12809161]

private def fusedPart1 : List Nat := [24782941,69615001]

private def fusedPart2 : List Nat := [75462661,101637901]

private def fusedPart3 : List Nat := [147305341,192137401]

private def fusedPart4 : List Nat := [216363421,261195481]

private def fusedPart5 : List Nat := [280966141,287370721]

private def fusedPart6 : List Nat := [300179881,333038161]

private def fusedPart7 : List Nat := [351416521,395691661]

private def fusedPart8 : List Nat := [422702281,472546621]

private def fusedPart9 : List Nat := [542997001,563603041]

private def fusedPart10 : List Nat := [608435101,626813461]

private def fusedPart11 : List Nat := [652431781,722882161]

private def fusedPart12 : List Nat := [742931281,747943561]

private def fusedPart13 : List Nat := [767157301,818393941]

private def fusedPart14 : List Nat := [819786241,831760021]

private def fusedPart15 : List Nat := [838164601,844012261]

private def fusedPart16 : List Nat := [890236621,914462641]

private def fusedPart17 : List Nat := [998279101,1029745081]

private def fusedPart18 : List Nat := [1030302001,1095183181]

private def fusedPart19 : List Nat := [1114396921,1119409201]

private def fusedPart20 : List Nat := [1165633561,1189859581]

private def fusedPart21 : List Nat := [1191251881,1203225661]

private def fusedPart22 : List Nat := [1261702261,1305142021]

private def fusedPart23 : List Nat := [1376984701,1388958481]

private def fusedPart24 : List Nat := [1401767641,1452447361]

private def fusedPart25 : List Nat := [1466648821,1536263821]

private def fusedPart26 : List Nat := [1537099201,1581095881]

private def fusedPart27 : List Nat := [1638180181,1652381641]

private def fusedPart28 : List Nat := [1721996641,1772676361]

private def fusedPart29 : List Nat := [1799686981,1811660761]

private def fusedPart30 : List Nat := [1952561521,1985419801]

private def fusedPart31 : List Nat := [1997393581,2003241241]

private def fusedPart32 : List Nat := [2048073301,2119915981]

private def fusedPart33 : List Nat := [2131889761,2144142001]

private def fusedPart34 : List Nat := [2188974061,2195378641]

private def fusedPart35 : List Nat := [2208744721,2278638181]

private def fusedPart36 : List Nat := [2279195101,2350480861]

private def fusedPart37 : List Nat := [2395312921,2400325201]

private def fusedPart38 : List Nat := [2419538941,2464371001]

private def fusedPart39 : List Nat := [2484141661,2491381621]

private def fusedPart40 : List Nat := [2503355401,2536213681]

private def fusedPart41 : List Nat := [2542618261,2554592041]

private def fusedPart42 : List Nat := [2566844281,2580210361]

private def fusedPart43 : List Nat := [2625877801,2650660741]

private def fusedPart44 : List Nat := [2675722141,2746172521]

private def fusedPart45 : List Nat := [2747564821,2765943181]

private def fusedPart46 : List Nat := [2766778561,2771790841]

private def fusedPart47 : List Nat := [2811610621,2855607301]

private def fusedPart48 : List Nat := [2914083901,2926057681]

private def fusedPart49 : List Nat := [2957523661,3021569461]

private def fusedPart50 : List Nat := [3022961761,3041340121]

private def fusedPart51 : List Nat := [3047187781,3093412141]

private def fusedPart52 : List Nat := [3117638161,3119030461]

private def fusedPart53 : List Nat := [3188645461,3232920601]

private def fusedPart54 : List Nat := [3304763281,3368809081]

private def fusedPart55 : List Nat := [3374378281,3380225941]

private def fusedPart56 : List Nat := [3393035101,3394427401]

private def fusedPart57 : List Nat := [3464877781,3508874461]

private def fusedPart58 : List Nat := [3565958761,3580160221]

private def fusedPart59 : List Nat := [3700454941,3727465561]

private def fusedPart60 : List Nat := [3739439341,3740274721]

private def fusedPart61 : List Nat := [3784271401,3880340101]

private def fusedPart62 : List Nat := [3913198381,3925172161]

private def fusedPart63 : List Nat := [3931019821,3931576741]

private def fusedPart64 : List Nat := [3975851881,4014836281]

private def fusedPart65 : List Nat := [4047694561,4052706841]

private def fusedPart66 : List Nat := [4071920581,4116752641]

private def fusedPart67 : List Nat := [4123157221,4136523301]

private def fusedPart68 : List Nat := [4155737041,4200569101]

private def fusedPart69 : List Nat := [4278259441,4303042381]

private def fusedPart70 : List Nat := [4323091501,4347317521]

private def fusedPart71 : List Nat := [4399946461,4411920241]

private def fusedPart72 : List Nat := [4419160201,4424172481]

private def fusedPart73 : List Nat := [4463992261,4470396841]

private def fusedPart74 : List Nat := [4481813701,4482370621]

private def fusedPart75 : List Nat := [4494622861,4507988941]

private def fusedPart76 : List Nat := [4603500721,4609905301]

private def fusedPart77 : List Nat := [4667546521,4673951101]

private def fusedPart78 : List Nat := [4693721761,4694557141]

private def fusedPart79 : List Nat := [4757767561,4771412101]

private def fusedPart80 : List Nat := [4783385881,4829053321]

private def fusedPart81 : List Nat := [4841862481,4853836261]

private def fusedPart82 : List Nat := [4878897661,4950740341]

private def fusedPart83 : List Nat := [4957144921,4969118701]

private def fusedPart84 : List Nat := [4974966361,5014786141]

private def fusedPart85 : List Nat := [5021190721,5045416741]

private def fusedPart86 : List Nat := [5116424041,5129233201]

private def fusedPart87 : List Nat := [5160699181,5224744981]

private def fusedPart88 : List Nat := [5226137281,5250363301]

private def fusedPart89 : List Nat := [5302156861,5322205981]

private def fusedPart90 : List Nat := [5352836581,5392656361]

private def fusedPart91 : List Nat := [5436096121,5436653041]

private def fusedPart92 : List Nat := [5507938801,5571984601]

private def fusedPart93 : List Nat := [5596210621,5597602921]

private def fusedPart94 : List Nat := [5667217921,5700076201]

private def fusedPart95 : List Nat := [5712049981,5724302221]

private def fusedPart96 : List Nat := [5783335741,5788904941]

private def fusedPart97 : List Nat := [5808118681,5852950741]

private def fusedPart98 : List Nat := [5858798401,5859355321]

private def fusedPart99 : List Nat := [5903630461,5943450241]

private def fusedPart100 : List Nat := [5980485421,6044531221]

private def fusedPart101 : List Nat := [6071541841,6083515621]

private def fusedPart102 : List Nat := [6134195341,6160370581]

private def fusedPart103 : List Nat := [6179027401,6206038021]

private def fusedPart104 : List Nat := [6218011801,6230820961]

private def fusedPart105 : List Nat := [6250870081,6275096101]

private def fusedPart106 : List Nat := [6319928161,6327725041]

private def fusedPart107 : List Nat := [6339698821,6346103401]

private def fusedPart108 : List Nat := [6351951061,6391770841]

private def fusedPart109 : List Nat := [6403744621,6410149201]

private def fusedPart110 : List Nat := [6481434961,6526267021]

private def fusedPart111 : List Nat := [6531279301,6537683881]

private def fusedPart112 : List Nat := [6550493041,6601729681]

private def fusedPart113 : List Nat := [6615095761,6622335721]

private def fusedPart114 : List Nat := [6667167781,6699190681]

private def fusedPart115 : List Nat := [6711164461,6781614841]

private def fusedPart116 : List Nat := [6877126621,6878518921]

private def fusedPart117 : List Nat := [6884923501,6896897281]

private def fusedPart118 : List Nat := [6897732661,6902744941]

private def fusedPart119 : List Nat := [6948969301,6960943081]

private def fusedPart120 : List Nat := [6973195321,6986561401]

private def fusedPart121 : List Nat := [7082073181,7088477761]

private def fusedPart122 : List Nat := [7089034681,7172294221]

private def fusedPart123 : List Nat := [7224366241,7248592261]

private def fusedPart124 : List Nat := [7249984561,7280615161]

private def fusedPart125 : List Nat := [7320434941,7332408721]

private def fusedPart126 : List Nat := [7429312801,7435717381]

private def fusedPart127 : List Nat := [7453538821,7460500321]

private def fusedPart128 : List Nat := [7594996501,7595831881]

private def fusedPart129 : List Nat := [7627854781,7639271641]

private def fusedPart130 : List Nat := [7639828561,7652080801]

private def fusedPart131 : List Nat := [7716683521,7780729321]

private def fusedPart132 : List Nat := [7786576981,7800778441]

private def fusedPart133 : List Nat := [7831409041,7870393441]

private def fusedPart134 : List Nat := [7915225501,7972309801]

def residues : List Nat := (((((((fusedPart0 ++ fusedPart1) ++ (fusedPart2 ++ fusedPart3)) ++ ((fusedPart4 ++ fusedPart5) ++ (fusedPart6 ++ fusedPart7))) ++ (((fusedPart8 ++ fusedPart9) ++ (fusedPart10 ++ fusedPart11)) ++ ((fusedPart12 ++ fusedPart13) ++ (fusedPart14 ++ fusedPart15)))) ++ ((((fusedPart16 ++ fusedPart17) ++ (fusedPart18 ++ fusedPart19)) ++ ((fusedPart20 ++ fusedPart21) ++ (fusedPart22 ++ fusedPart23))) ++ (((fusedPart24 ++ fusedPart25) ++ (fusedPart26 ++ fusedPart27)) ++ ((fusedPart28 ++ fusedPart29) ++ (fusedPart30 ++ (fusedPart31 ++ fusedPart32)))))) ++ (((((fusedPart33 ++ fusedPart34) ++ (fusedPart35 ++ fusedPart36)) ++ ((fusedPart37 ++ fusedPart38) ++ (fusedPart39 ++ fusedPart40))) ++ (((fusedPart41 ++ fusedPart42) ++ (fusedPart43 ++ fusedPart44)) ++ ((fusedPart45 ++ fusedPart46) ++ (fusedPart47 ++ (fusedPart48 ++ fusedPart49))))) ++ ((((fusedPart50 ++ fusedPart51) ++ (fusedPart52 ++ fusedPart53)) ++ ((fusedPart54 ++ fusedPart55) ++ (fusedPart56 ++ fusedPart57))) ++ (((fusedPart58 ++ fusedPart59) ++ (fusedPart60 ++ fusedPart61)) ++ ((fusedPart62 ++ fusedPart63) ++ (fusedPart64 ++ (fusedPart65 ++ fusedPart66))))))) ++ ((((((fusedPart67 ++ fusedPart68) ++ (fusedPart69 ++ fusedPart70)) ++ ((fusedPart71 ++ fusedPart72) ++ (fusedPart73 ++ fusedPart74))) ++ (((fusedPart75 ++ fusedPart76) ++ (fusedPart77 ++ fusedPart78)) ++ ((fusedPart79 ++ fusedPart80) ++ (fusedPart81 ++ (fusedPart82 ++ fusedPart83))))) ++ ((((fusedPart84 ++ fusedPart85) ++ (fusedPart86 ++ fusedPart87)) ++ ((fusedPart88 ++ fusedPart89) ++ (fusedPart90 ++ fusedPart91))) ++ (((fusedPart92 ++ fusedPart93) ++ (fusedPart94 ++ fusedPart95)) ++ ((fusedPart96 ++ fusedPart97) ++ (fusedPart98 ++ (fusedPart99 ++ fusedPart100)))))) ++ (((((fusedPart101 ++ fusedPart102) ++ (fusedPart103 ++ fusedPart104)) ++ ((fusedPart105 ++ fusedPart106) ++ (fusedPart107 ++ fusedPart108))) ++ (((fusedPart109 ++ fusedPart110) ++ (fusedPart111 ++ fusedPart112)) ++ ((fusedPart113 ++ fusedPart114) ++ (fusedPart115 ++ (fusedPart116 ++ fusedPart117))))) ++ ((((fusedPart118 ++ fusedPart119) ++ (fusedPart120 ++ fusedPart121)) ++ ((fusedPart122 ++ fusedPart123) ++ (fusedPart124 ++ fusedPart125))) ++ (((fusedPart126 ++ fusedPart127) ++ (fusedPart128 ++ fusedPart129)) ++ ((fusedPart130 ++ fusedPart131) ++ (fusedPart132 ++ (fusedPart133 ++ fusedPart134))))))))

inductive PrefixLookup where
  | leaf (values : List Nat)
  | branch (pivot : Nat) (lo hi : PrefixLookup)

def PrefixLookup.values : PrefixLookup → List Nat
  | .leaf xs => xs
  | .branch _ lo hi => lo.values ++ hi.values

def PrefixLookup.accepts (r : Nat) : PrefixLookup → Bool
  | .leaf xs => decide (r ∈ xs)
  | .branch pivot lo hi => if r < pivot then lo.accepts r else hi.accepts r

private theorem PrefixLookup.accepts_sound {r : Nat} {t : PrefixLookup}
    (hit : t.accepts r = true) : r ∈ t.values := by
  induction t with
  | leaf xs => exact of_decide_eq_true hit
  | branch pivot lo hi lhs rhs =>
    by_cases side : r<pivot
    · have good : lo.accepts r=true := by simpa only [PrefixLookup.accepts,if_pos side] using hit
      exact List.mem_append_left _ (lhs good)
    · have good : hi.accepts r=true := by simpa only [PrefixLookup.accepts,if_neg side] using hit
      exact List.mem_append_right _ (rhs good)

def prefixLookup : PrefixLookup := (.branch 4123157221 ((.branch 2131889761 ((.branch 890236621 ((.branch 422702281 ((.branch 216363421 ((.branch 75462661 ((.branch 24782941 (.leaf fusedPart0) (.leaf fusedPart1))) ((.branch 147305341 (.leaf fusedPart2) (.leaf fusedPart3))))) ((.branch 300179881 ((.branch 280966141 (.leaf fusedPart4) (.leaf fusedPart5))) ((.branch 351416521 (.leaf fusedPart6) (.leaf fusedPart7))))))) ((.branch 742931281 ((.branch 608435101 ((.branch 542997001 (.leaf fusedPart8) (.leaf fusedPart9))) ((.branch 652431781 (.leaf fusedPart10) (.leaf fusedPart11))))) ((.branch 819786241 ((.branch 767157301 (.leaf fusedPart12) (.leaf fusedPart13))) ((.branch 838164601 (.leaf fusedPart14) (.leaf fusedPart15))))))))) ((.branch 1401767641 ((.branch 1165633561 ((.branch 1030302001 ((.branch 998279101 (.leaf fusedPart16) (.leaf fusedPart17))) ((.branch 1114396921 (.leaf fusedPart18) (.leaf fusedPart19))))) ((.branch 1261702261 ((.branch 1191251881 (.leaf fusedPart20) (.leaf fusedPart21))) ((.branch 1376984701 (.leaf fusedPart22) (.leaf fusedPart23))))))) ((.branch 1721996641 ((.branch 1537099201 ((.branch 1466648821 (.leaf fusedPart24) (.leaf fusedPart25))) ((.branch 1638180181 (.leaf fusedPart26) (.leaf fusedPart27))))) ((.branch 1952561521 ((.branch 1799686981 (.leaf fusedPart28) (.leaf fusedPart29))) ((.branch 1997393581 (.leaf fusedPart30) ((.branch 2048073301 (.leaf fusedPart31) (.leaf fusedPart32))))))))))))) ((.branch 3022961761 ((.branch 2542618261 ((.branch 2395312921 ((.branch 2208744721 ((.branch 2188974061 (.leaf fusedPart33) (.leaf fusedPart34))) ((.branch 2279195101 (.leaf fusedPart35) (.leaf fusedPart36))))) ((.branch 2484141661 ((.branch 2419538941 (.leaf fusedPart37) (.leaf fusedPart38))) ((.branch 2503355401 (.leaf fusedPart39) (.leaf fusedPart40))))))) ((.branch 2747564821 ((.branch 2625877801 ((.branch 2566844281 (.leaf fusedPart41) (.leaf fusedPart42))) ((.branch 2675722141 (.leaf fusedPart43) (.leaf fusedPart44))))) ((.branch 2811610621 ((.branch 2766778561 (.leaf fusedPart45) (.leaf fusedPart46))) ((.branch 2914083901 (.leaf fusedPart47) ((.branch 2957523661 (.leaf fusedPart48) (.leaf fusedPart49))))))))))) ((.branch 3565958761 ((.branch 3304763281 ((.branch 3117638161 ((.branch 3047187781 (.leaf fusedPart50) (.leaf fusedPart51))) ((.branch 3188645461 (.leaf fusedPart52) (.leaf fusedPart53))))) ((.branch 3393035101 ((.branch 3374378281 (.leaf fusedPart54) (.leaf fusedPart55))) ((.branch 3464877781 (.leaf fusedPart56) (.leaf fusedPart57))))))) ((.branch 3913198381 ((.branch 3739439341 ((.branch 3700454941 (.leaf fusedPart58) (.leaf fusedPart59))) ((.branch 3784271401 (.leaf fusedPart60) (.leaf fusedPart61))))) ((.branch 3975851881 ((.branch 3931019821 (.leaf fusedPart62) (.leaf fusedPart63))) ((.branch 4047694561 (.leaf fusedPart64) ((.branch 4071920581 (.leaf fusedPart65) (.leaf fusedPart66))))))))))))))) ((.branch 6071541841 ((.branch 4974966361 ((.branch 4494622861 ((.branch 4399946461 ((.branch 4278259441 ((.branch 4155737041 (.leaf fusedPart67) (.leaf fusedPart68))) ((.branch 4323091501 (.leaf fusedPart69) (.leaf fusedPart70))))) ((.branch 4463992261 ((.branch 4419160201 (.leaf fusedPart71) (.leaf fusedPart72))) ((.branch 4481813701 (.leaf fusedPart73) (.leaf fusedPart74))))))) ((.branch 4757767561 ((.branch 4667546521 ((.branch 4603500721 (.leaf fusedPart75) (.leaf fusedPart76))) ((.branch 4693721761 (.leaf fusedPart77) (.leaf fusedPart78))))) ((.branch 4841862481 ((.branch 4783385881 (.leaf fusedPart79) (.leaf fusedPart80))) ((.branch 4878897661 (.leaf fusedPart81) ((.branch 4957144921 (.leaf fusedPart82) (.leaf fusedPart83))))))))))) ((.branch 5507938801 ((.branch 5226137281 ((.branch 5116424041 ((.branch 5021190721 (.leaf fusedPart84) (.leaf fusedPart85))) ((.branch 5160699181 (.leaf fusedPart86) (.leaf fusedPart87))))) ((.branch 5352836581 ((.branch 5302156861 (.leaf fusedPart88) (.leaf fusedPart89))) ((.branch 5436096121 (.leaf fusedPart90) (.leaf fusedPart91))))))) ((.branch 5783335741 ((.branch 5667217921 ((.branch 5596210621 (.leaf fusedPart92) (.leaf fusedPart93))) ((.branch 5712049981 (.leaf fusedPart94) (.leaf fusedPart95))))) ((.branch 5858798401 ((.branch 5808118681 (.leaf fusedPart96) (.leaf fusedPart97))) ((.branch 5903630461 (.leaf fusedPart98) ((.branch 5980485421 (.leaf fusedPart99) (.leaf fusedPart100))))))))))))) ((.branch 6897732661 ((.branch 6403744621 ((.branch 6250870081 ((.branch 6179027401 ((.branch 6134195341 (.leaf fusedPart101) (.leaf fusedPart102))) ((.branch 6218011801 (.leaf fusedPart103) (.leaf fusedPart104))))) ((.branch 6339698821 ((.branch 6319928161 (.leaf fusedPart105) (.leaf fusedPart106))) ((.branch 6351951061 (.leaf fusedPart107) (.leaf fusedPart108))))))) ((.branch 6615095761 ((.branch 6531279301 ((.branch 6481434961 (.leaf fusedPart109) (.leaf fusedPart110))) ((.branch 6550493041 (.leaf fusedPart111) (.leaf fusedPart112))))) ((.branch 6711164461 ((.branch 6667167781 (.leaf fusedPart113) (.leaf fusedPart114))) ((.branch 6877126621 (.leaf fusedPart115) ((.branch 6884923501 (.leaf fusedPart116) (.leaf fusedPart117))))))))))) ((.branch 7429312801 ((.branch 7089034681 ((.branch 6973195321 ((.branch 6948969301 (.leaf fusedPart118) (.leaf fusedPart119))) ((.branch 7082073181 (.leaf fusedPart120) (.leaf fusedPart121))))) ((.branch 7249984561 ((.branch 7224366241 (.leaf fusedPart122) (.leaf fusedPart123))) ((.branch 7320434941 (.leaf fusedPart124) (.leaf fusedPart125))))))) ((.branch 7639828561 ((.branch 7594996501 ((.branch 7453538821 (.leaf fusedPart126) (.leaf fusedPart127))) ((.branch 7627854781 (.leaf fusedPart128) (.leaf fusedPart129))))) ((.branch 7786576981 ((.branch 7716683521 (.leaf fusedPart130) (.leaf fusedPart131))) ((.branch 7831409041 (.leaf fusedPart132) ((.branch 7915225501 (.leaf fusedPart133) (.leaf fusedPart134))))))))))))))))

private theorem prefix_lookup_mem {r : Nat} (hit : prefixLookup.accepts r=true) : r∈residues := by
  change r ∈ prefixLookup.values
  exact PrefixLookup.accepts_sound hit

end SierpinskiBitmapRange17
namespace NumericalCoverage
open SierpinskiBitmapRange17
theorem prefix_checked : walk (fun r => prefixLookup.accepts r) prefixMasks 278460 1=true := by decide +kernel
#print axioms prefix_checked
theorem positive_prefixMasks : prefixMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
#print axioms positive_prefixMasks
theorem positive_restMasks : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
#print axioms positive_restMasks
theorem prefix_product : 278460*(prefixMasks.map (fun e => e.1)).prod=prefixMod := by decide +kernel
#print axioms prefix_product
theorem tail_product : prefixMod*(restMasks.map (fun e => e.1)).prod=stride := by decide +kernel
#print axioms tail_product
def original : List (Nat × Nat) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]
def fullMask (p : Nat) : Bool := original.all (fun v => v.2.testBit (p%v.1))
theorem origin : (List.range 9).all (fun j => decide (j=0) || !(fullMask (278460*j+1)))=true := by decide +kernel
#print axioms origin
theorem original_11 : (11,1594) ∈ original := by decide +kernel
#print axioms original_11
theorem original_19 : (19,7558) ∈ original := by decide +kernel
#print axioms original_19
theorem original_23 : (23,4178) ∈ original := by decide +kernel
#print axioms original_23
theorem original_29 : (29,6588774) ∈ original := by decide +kernel
#print axioms original_29
theorem original_31 : (31,1916651182) ∈ original := by decide +kernel
#print axioms original_31
theorem original_37 : (37,12048781294) ∈ original := by decide +kernel
#print axioms original_37
theorem original_41 : (41,1867241186814) ∈ original := by decide +kernel
#print axioms original_41
theorem original_43 : (43,340798646) ∈ original := by decide +kernel
#print axioms original_43
theorem original_47 : (47,18835637523434) ∈ original := by decide +kernel
#print axioms original_47
theorem original_53 : (53,1235138021096878) ∈ original := by decide +kernel
#print axioms original_53
theorem original_59 : (59,2323434605418366) ∈ original := by decide +kernel
#print axioms original_59
theorem original_61 : (61,2273613226524528638) ∈ original := by decide +kernel
#print axioms original_61
theorem original_67 : (67,3660145826484698782) ∈ original := by decide +kernel
#print axioms original_67
theorem original_71 : (71,1904538357533391683582) ∈ original := by decide +kernel
#print axioms original_71
theorem original_73 : (73,801827491959699061758) ∈ original := by decide +kernel
#print axioms original_73
theorem original_79 : (79,90262783041439694060286) ∈ original := by decide +kernel
#print axioms original_79
theorem original_83 : (83,1257535800131598351022014) ∈ original := by decide +kernel
#print axioms original_83
theorem original_89 : (89,46407209737292398989844478) ∈ original := by decide +kernel
#print axioms original_89
theorem original_97 : (97,13273208295288282532824480766) ∈ original := by decide +kernel
#print axioms original_97
theorem original_101 : (101,2182831581441917915888233737982) ∈ original := by decide +kernel
#print axioms original_101
theorem original_103 : (103,216860567636961622674791858174) ∈ original := by decide +kernel
#print axioms original_103
theorem original_107 : (107,1534246092520493449164376367102) ∈ original := by decide +kernel
#print axioms original_107
theorem original_109 : (109,131160268505048864256579317530622) ∈ original := by decide +kernel
#print axioms original_109
theorem original_113 : (113,2086600993532990144149029168045694) ∈ original := by decide +kernel
#print axioms original_113
theorem original_127 : (127,4624538610445492180189527913733283838) ∈ original := by decide +kernel
#print axioms original_127
end NumericalCoverage
