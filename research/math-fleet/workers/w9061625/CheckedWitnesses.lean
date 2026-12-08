import ProofDataFinal

namespace PartitionPrimeData
open PartitionPrimeCertificate
open A239207Counts


private def oBlock (b : Nat) := checkBlock ordinaryOK ordinaryCount 64 b
private theorem oSplit {b : Nat} :
    checkBlock ordinaryOK ordinaryCount 8 (8*b+0) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+1) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+2) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+3) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+4) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+5) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+6) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+7) = true →
    oBlock b = true := @coverEight ordinaryOK ordinaryCount 8 b (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o0 : oBlock 0 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o1 : oBlock 1 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o2 : oBlock 2 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o3 : oBlock 3 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o4 : oBlock 4 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o5 : oBlock 5 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o6 : oBlock 6 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o7 : oBlock 7 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o8 : oBlock 8 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o9 : oBlock 9 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o10 : oBlock 10 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o11 : oBlock 11 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o12 : oBlock 12 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o13 : oBlock 13 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o14 : oBlock 14 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o15 : oBlock 15 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o16 : oBlock 16 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o17 : oBlock 17 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o18 : oBlock 18 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o19 : oBlock 19 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o20 : oBlock 20 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o21 : oBlock 21 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o22 : oBlock 22 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o23 : oBlock 23 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o24 : oBlock 24 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o25 : oBlock 25 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o26 : oBlock 26 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o27 : oBlock 27 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o28 : oBlock 28 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o29 : oBlock 29 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o30 : oBlock 30 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o31 : oBlock 31 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o32 : oBlock 32 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o33 : oBlock 33 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o34 : oBlock 34 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o35 : oBlock 35 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o36 : oBlock 36 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o37 : oBlock 37 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o38 : oBlock 38 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o39 : oBlock 39 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o40 : oBlock 40 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o41 : oBlock 41 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o42 : oBlock 42 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o43 : oBlock 43 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o44 : oBlock 44 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o45 : oBlock 45 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o46 : oBlock 46 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o47 : oBlock 47 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o48 : oBlock 48 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o49 : oBlock 49 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o50 : oBlock 50 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o51 : oBlock 51 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o52 : oBlock 52 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o53 : oBlock 53 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o54 : oBlock 54 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o55 : oBlock 55 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o56 : oBlock 56 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o57 : oBlock 57 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o58 : oBlock 58 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o59 : oBlock 59 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o60 : oBlock 60 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o61 : oBlock 61 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o62 : oBlock 62 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o63 : oBlock 63 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o64 : oBlock 64 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o65 : oBlock 65 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o66 : oBlock 66 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o67 : oBlock 67 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o68 : oBlock 68 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o69 : oBlock 69 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o70 : oBlock 70 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o71 : oBlock 71 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o72 : oBlock 72 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o73 : oBlock 73 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o74 : oBlock 74 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o75 : oBlock 75 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o76 : oBlock 76 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o77 : oBlock 77 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o78 : oBlock 78 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o79 : oBlock 79 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o80 : oBlock 80 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o81 : oBlock 81 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o82 : oBlock 82 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o83 : oBlock 83 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o84 : oBlock 84 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o85 : oBlock 85 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o86 : oBlock 86 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o87 : oBlock 87 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o88 : oBlock 88 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o89 : oBlock 89 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o90 : oBlock 90 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o91 : oBlock 91 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o92 : oBlock 92 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o93 : oBlock 93 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o94 : oBlock 94 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o95 : oBlock 95 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o96 : oBlock 96 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o97 : oBlock 97 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o98 : oBlock 98 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o99 : oBlock 99 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o100 : oBlock 100 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o101 : oBlock 101 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o102 : oBlock 102 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o103 : oBlock 103 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o104 : oBlock 104 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o105 : oBlock 105 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o106 : oBlock 106 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o107 : oBlock 107 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o108 : oBlock 108 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o109 : oBlock 109 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o110 : oBlock 110 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o111 : oBlock 111 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o112 : oBlock 112 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o113 : oBlock 113 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o114 : oBlock 114 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o115 : oBlock 115 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o116 : oBlock 116 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o117 : oBlock 117 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o118 : oBlock 118 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o119 : oBlock 119 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o120 : oBlock 120 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o121 : oBlock 121 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o122 : oBlock 122 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o123 : oBlock 123 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o124 : oBlock 124 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o125 : oBlock 125 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o126 : oBlock 126 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o127 : oBlock 127 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o128 : oBlock 128 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o129 : oBlock 129 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o130 : oBlock 130 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o131 : oBlock 131 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o132 : oBlock 132 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o133 : oBlock 133 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o134 : oBlock 134 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o135 : oBlock 135 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o136 : oBlock 136 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o137 : oBlock 137 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o138 : oBlock 138 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o139 : oBlock 139 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o140 : oBlock 140 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o141 : oBlock 141 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o142 : oBlock 142 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o143 : oBlock 143 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o144 : oBlock 144 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o145 : oBlock 145 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o146 : oBlock 146 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o147 : oBlock 147 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o148 : oBlock 148 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o149 : oBlock 149 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o150 : oBlock 150 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o151 : oBlock 151 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o152 : oBlock 152 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o153 : oBlock 153 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o154 : oBlock 154 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o155 : oBlock 155 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o156 : oBlock 156 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o157 : oBlock 157 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o158 : oBlock 158 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o159 : oBlock 159 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o160 : oBlock 160 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o161 : oBlock 161 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o162 : oBlock 162 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o163 : oBlock 163 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o164 : oBlock 164 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o165 : oBlock 165 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o166 : oBlock 166 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o167 : oBlock 167 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o168 : oBlock 168 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o169 : oBlock 169 = true := by apply oSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem o170 : oBlock 170 = true := by apply oSplit <;> decide +kernel

private theorem oBlocks : ∀ b, b ≤ 170 → oBlock b = true
  | 0, _ => o0
  | 1, _ => o1
  | 2, _ => o2
  | 3, _ => o3
  | 4, _ => o4
  | 5, _ => o5
  | 6, _ => o6
  | 7, _ => o7
  | 8, _ => o8
  | 9, _ => o9
  | 10, _ => o10
  | 11, _ => o11
  | 12, _ => o12
  | 13, _ => o13
  | 14, _ => o14
  | 15, _ => o15
  | 16, _ => o16
  | 17, _ => o17
  | 18, _ => o18
  | 19, _ => o19
  | 20, _ => o20
  | 21, _ => o21
  | 22, _ => o22
  | 23, _ => o23
  | 24, _ => o24
  | 25, _ => o25
  | 26, _ => o26
  | 27, _ => o27
  | 28, _ => o28
  | 29, _ => o29
  | 30, _ => o30
  | 31, _ => o31
  | 32, _ => o32
  | 33, _ => o33
  | 34, _ => o34
  | 35, _ => o35
  | 36, _ => o36
  | 37, _ => o37
  | 38, _ => o38
  | 39, _ => o39
  | 40, _ => o40
  | 41, _ => o41
  | 42, _ => o42
  | 43, _ => o43
  | 44, _ => o44
  | 45, _ => o45
  | 46, _ => o46
  | 47, _ => o47
  | 48, _ => o48
  | 49, _ => o49
  | 50, _ => o50
  | 51, _ => o51
  | 52, _ => o52
  | 53, _ => o53
  | 54, _ => o54
  | 55, _ => o55
  | 56, _ => o56
  | 57, _ => o57
  | 58, _ => o58
  | 59, _ => o59
  | 60, _ => o60
  | 61, _ => o61
  | 62, _ => o62
  | 63, _ => o63
  | 64, _ => o64
  | 65, _ => o65
  | 66, _ => o66
  | 67, _ => o67
  | 68, _ => o68
  | 69, _ => o69
  | 70, _ => o70
  | 71, _ => o71
  | 72, _ => o72
  | 73, _ => o73
  | 74, _ => o74
  | 75, _ => o75
  | 76, _ => o76
  | 77, _ => o77
  | 78, _ => o78
  | 79, _ => o79
  | 80, _ => o80
  | 81, _ => o81
  | 82, _ => o82
  | 83, _ => o83
  | 84, _ => o84
  | 85, _ => o85
  | 86, _ => o86
  | 87, _ => o87
  | 88, _ => o88
  | 89, _ => o89
  | 90, _ => o90
  | 91, _ => o91
  | 92, _ => o92
  | 93, _ => o93
  | 94, _ => o94
  | 95, _ => o95
  | 96, _ => o96
  | 97, _ => o97
  | 98, _ => o98
  | 99, _ => o99
  | 100, _ => o100
  | 101, _ => o101
  | 102, _ => o102
  | 103, _ => o103
  | 104, _ => o104
  | 105, _ => o105
  | 106, _ => o106
  | 107, _ => o107
  | 108, _ => o108
  | 109, _ => o109
  | 110, _ => o110
  | 111, _ => o111
  | 112, _ => o112
  | 113, _ => o113
  | 114, _ => o114
  | 115, _ => o115
  | 116, _ => o116
  | 117, _ => o117
  | 118, _ => o118
  | 119, _ => o119
  | 120, _ => o120
  | 121, _ => o121
  | 122, _ => o122
  | 123, _ => o123
  | 124, _ => o124
  | 125, _ => o125
  | 126, _ => o126
  | 127, _ => o127
  | 128, _ => o128
  | 129, _ => o129
  | 130, _ => o130
  | 131, _ => o131
  | 132, _ => o132
  | 133, _ => o133
  | 134, _ => o134
  | 135, _ => o135
  | 136, _ => o136
  | 137, _ => o137
  | 138, _ => o138
  | 139, _ => o139
  | 140, _ => o140
  | 141, _ => o141
  | 142, _ => o142
  | 143, _ => o143
  | 144, _ => o144
  | 145, _ => o145
  | 146, _ => o146
  | 147, _ => o147
  | 148, _ => o148
  | 149, _ => o149
  | 150, _ => o150
  | 151, _ => o151
  | 152, _ => o152
  | 153, _ => o153
  | 154, _ => o154
  | 155, _ => o155
  | 156, _ => o156
  | 157, _ => o157
  | 158, _ => o158
  | 159, _ => o159
  | 160, _ => o160
  | 161, _ => o161
  | 162, _ => o162
  | 163, _ => o163
  | 164, _ => o164
  | 165, _ => o165
  | 166, _ => o166
  | 167, _ => o167
  | 168, _ => o168
  | 169, _ => o169
  | 170, _ => o170
  | b+171, h => by omega

private def targetOK (n : Nat) : Bool :=
  if n < 2 then true else witnessOK pValue qValue n

private def wBlock (b : Nat) := checkBlock targetOK 1001 8 b
private theorem wSplit {b : Nat} :
    checkBlock targetOK 1001 1 (8*b+0) = true →
    checkBlock targetOK 1001 1 (8*b+1) = true →
    checkBlock targetOK 1001 1 (8*b+2) = true →
    checkBlock targetOK 1001 1 (8*b+3) = true →
    checkBlock targetOK 1001 1 (8*b+4) = true →
    checkBlock targetOK 1001 1 (8*b+5) = true →
    checkBlock targetOK 1001 1 (8*b+6) = true →
    checkBlock targetOK 1001 1 (8*b+7) = true →
    wBlock b = true := @coverEight targetOK 1001 1 b (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w0 : wBlock 0 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1 : wBlock 1 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2 : wBlock 2 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w3 : wBlock 3 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w4 : wBlock 4 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w5 : wBlock 5 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w6 : wBlock 6 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w7 : wBlock 7 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w8 : wBlock 8 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w9 : wBlock 9 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w10 : wBlock 10 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w11 : wBlock 11 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w12 : wBlock 12 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w13 : wBlock 13 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w14 : wBlock 14 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w15 : wBlock 15 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w16 : wBlock 16 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w17 : wBlock 17 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w18 : wBlock 18 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w19 : wBlock 19 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w20 : wBlock 20 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w21 : wBlock 21 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w22 : wBlock 22 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w23 : wBlock 23 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w24 : wBlock 24 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w25 : wBlock 25 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w26 : wBlock 26 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w27 : wBlock 27 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w28 : wBlock 28 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w29 : wBlock 29 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w30 : wBlock 30 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w31 : wBlock 31 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w32 : wBlock 32 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w33 : wBlock 33 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w34 : wBlock 34 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w35 : wBlock 35 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w36 : wBlock 36 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w37 : wBlock 37 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w38 : wBlock 38 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w39 : wBlock 39 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w40 : wBlock 40 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w41 : wBlock 41 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w42 : wBlock 42 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w43 : wBlock 43 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w44 : wBlock 44 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w45 : wBlock 45 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w46 : wBlock 46 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w47 : wBlock 47 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w48 : wBlock 48 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w49 : wBlock 49 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w50 : wBlock 50 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w51 : wBlock 51 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w52 : wBlock 52 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w53 : wBlock 53 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w54 : wBlock 54 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w55 : wBlock 55 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w56 : wBlock 56 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w57 : wBlock 57 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w58 : wBlock 58 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w59 : wBlock 59 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w60 : wBlock 60 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w61 : wBlock 61 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w62 : wBlock 62 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w63 : wBlock 63 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w64 : wBlock 64 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w65 : wBlock 65 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w66 : wBlock 66 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w67 : wBlock 67 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w68 : wBlock 68 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w69 : wBlock 69 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w70 : wBlock 70 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w71 : wBlock 71 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w72 : wBlock 72 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w73 : wBlock 73 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w74 : wBlock 74 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w75 : wBlock 75 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w76 : wBlock 76 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w77 : wBlock 77 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w78 : wBlock 78 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w79 : wBlock 79 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w80 : wBlock 80 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w81 : wBlock 81 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w82 : wBlock 82 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w83 : wBlock 83 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w84 : wBlock 84 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w85 : wBlock 85 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w86 : wBlock 86 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w87 : wBlock 87 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w88 : wBlock 88 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w89 : wBlock 89 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w90 : wBlock 90 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w91 : wBlock 91 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w92 : wBlock 92 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w93 : wBlock 93 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w94 : wBlock 94 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w95 : wBlock 95 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w96 : wBlock 96 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w97 : wBlock 97 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w98 : wBlock 98 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w99 : wBlock 99 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w100 : wBlock 100 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w101 : wBlock 101 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w102 : wBlock 102 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w103 : wBlock 103 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w104 : wBlock 104 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w105 : wBlock 105 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w106 : wBlock 106 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w107 : wBlock 107 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w108 : wBlock 108 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w109 : wBlock 109 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w110 : wBlock 110 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w111 : wBlock 111 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w112 : wBlock 112 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w113 : wBlock 113 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w114 : wBlock 114 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w115 : wBlock 115 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w116 : wBlock 116 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w117 : wBlock 117 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w118 : wBlock 118 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w119 : wBlock 119 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w120 : wBlock 120 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w121 : wBlock 121 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w122 : wBlock 122 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w123 : wBlock 123 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w124 : wBlock 124 = true := by apply wSplit <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w125 : wBlock 125 = true := by apply wSplit <;> decide +kernel

private theorem wBlocks : ∀ b, b ≤ 125 → wBlock b = true
  | 0, _ => w0
  | 1, _ => w1
  | 2, _ => w2
  | 3, _ => w3
  | 4, _ => w4
  | 5, _ => w5
  | 6, _ => w6
  | 7, _ => w7
  | 8, _ => w8
  | 9, _ => w9
  | 10, _ => w10
  | 11, _ => w11
  | 12, _ => w12
  | 13, _ => w13
  | 14, _ => w14
  | 15, _ => w15
  | 16, _ => w16
  | 17, _ => w17
  | 18, _ => w18
  | 19, _ => w19
  | 20, _ => w20
  | 21, _ => w21
  | 22, _ => w22
  | 23, _ => w23
  | 24, _ => w24
  | 25, _ => w25
  | 26, _ => w26
  | 27, _ => w27
  | 28, _ => w28
  | 29, _ => w29
  | 30, _ => w30
  | 31, _ => w31
  | 32, _ => w32
  | 33, _ => w33
  | 34, _ => w34
  | 35, _ => w35
  | 36, _ => w36
  | 37, _ => w37
  | 38, _ => w38
  | 39, _ => w39
  | 40, _ => w40
  | 41, _ => w41
  | 42, _ => w42
  | 43, _ => w43
  | 44, _ => w44
  | 45, _ => w45
  | 46, _ => w46
  | 47, _ => w47
  | 48, _ => w48
  | 49, _ => w49
  | 50, _ => w50
  | 51, _ => w51
  | 52, _ => w52
  | 53, _ => w53
  | 54, _ => w54
  | 55, _ => w55
  | 56, _ => w56
  | 57, _ => w57
  | 58, _ => w58
  | 59, _ => w59
  | 60, _ => w60
  | 61, _ => w61
  | 62, _ => w62
  | 63, _ => w63
  | 64, _ => w64
  | 65, _ => w65
  | 66, _ => w66
  | 67, _ => w67
  | 68, _ => w68
  | 69, _ => w69
  | 70, _ => w70
  | 71, _ => w71
  | 72, _ => w72
  | 73, _ => w73
  | 74, _ => w74
  | 75, _ => w75
  | 76, _ => w76
  | 77, _ => w77
  | 78, _ => w78
  | 79, _ => w79
  | 80, _ => w80
  | 81, _ => w81
  | 82, _ => w82
  | 83, _ => w83
  | 84, _ => w84
  | 85, _ => w85
  | 86, _ => w86
  | 87, _ => w87
  | 88, _ => w88
  | 89, _ => w89
  | 90, _ => w90
  | 91, _ => w91
  | 92, _ => w92
  | 93, _ => w93
  | 94, _ => w94
  | 95, _ => w95
  | 96, _ => w96
  | 97, _ => w97
  | 98, _ => w98
  | 99, _ => w99
  | 100, _ => w100
  | 101, _ => w101
  | 102, _ => w102
  | 103, _ => w103
  | 104, _ => w104
  | 105, _ => w105
  | 106, _ => w106
  | 107, _ => w107
  | 108, _ => w108
  | 109, _ => w109
  | 110, _ => w110
  | 111, _ => w111
  | 112, _ => w112
  | 113, _ => w113
  | 114, _ => w114
  | 115, _ => w115
  | 116, _ => w116
  | 117, _ => w117
  | 118, _ => w118
  | 119, _ => w119
  | 120, _ => w120
  | 121, _ => w121
  | 122, _ => w122
  | 123, _ => w123
  | 124, _ => w124
  | 125, _ => w125
  | b+126, h => by omega

private theorem known_primes (j : Nat) : ByDivisors (primeValue j) := by
  apply primeValues coreLucas _ j
  exact checkBlock_sound ordinaryOK ordinaryCount 64 (by decide) oBlocks

theorem certified_witness (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :
    ∃ k, 0 < k ∧ k ≤ n ∧ ByDivisors (expression pValue qValue n k) := by
  have hv := checkBlock_sound targetOK 1001 8 (by decide) wBlocks n (by omega)
  have lo2 : ¬ n < 2 := by omega
  exact witness_from_checks pValue qValue n plusByDivisors known_primes (by simpa [targetOK,lo2] using hv)

end PartitionPrimeData

theorem OMA.solution : OMA.R_oeis_a239207_R1.H1 := by
  intro n lo hi
  obtain ⟨hp,hq⟩ := A239207Counts.counts_correct n lo hi
  obtain ⟨k,hk,hb,prime⟩ := PartitionPrimeData.certified_witness n lo hi
  have hpw : (PartitionPrimeData.expression A239207Counts.pValue A239207Counts.qValue n k).Prime := Nat.prime_def.mpr prime
  exact ⟨k,hk,hb,by simpa only [OMA.S_oeis_a239207.r,hp,hq,PartitionPrimeData.expression] using hpw⟩
