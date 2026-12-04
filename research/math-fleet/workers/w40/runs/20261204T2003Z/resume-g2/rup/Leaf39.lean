import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace W40Leaf
theorem unsat (P : Nat → Prop)
    (c1 : (P 110) → (¬ P 111) → (P 161) → False)
    (c2 : (P 133) → (¬ P 134) → (P 161) → False)
    (c3 : (P 277) → (¬ P 278) → (P 305) → False)
    (c4 : (P 321) → (¬ P 322) → (P 531) → False)
    (c5 : (P 376) → (¬ P 377) → (P 531) → False)
    (c6 : (¬ P 405) → (P 406) → (¬ P 477) → False)
    (c7 : (¬ P 405) → (P 407) → (¬ P 478) → False)
    (c8 : (¬ P 467) → (P 468) → (¬ P 551) → False)
    (c9 : (¬ P 477) → (P 480) → (¬ P 507) → False)
    (c10 : (¬ P 480) → (P 491) → (¬ P 512) → False)
    (c11 : (P 490) → (¬ P 491) → (P 541) → False)
    (c12 : (P 505) → (¬ P 507) → (P 512) → False)
    (c13 : (P 506) → (¬ P 507) → (P 531) → False)
    (c14 : (P 511) → (¬ P 512) → (P 541) → False)
    (c15 : (¬ P 531) → (P 535) → (¬ P 551) → False)
    (c16 : (P 2) → (P 124) → (P 320) → False)
    (c17 : (P 3) → (P 135) → (P 375) → False)
    (c18 : (P 4) → (P 142) → (P 396) → False)
    (c19 : (P 17) → (P 220) → (P 396) → False)
    (c20 : (P 29) → (P 286) → (P 396) → False)
    (c21 : (P 40) → (P 341) → (P 396) → False)
    (c22 : (P 106) → (P 197) → (P 278) → False)
    (c23 : (P 106) → (P 197) → (P 279) → False)
    (c24 : (P 106) → (P 200) → (P 305) → False)
    (c25 : (P 107) → (P 211) → (P 360) → False)
    (c26 : (P 108) → (P 220) → (P 396) → False)
    (c27 : (P 110) → (P 239) → (P 478) → False)
    (c28 : (P 111) → (P 247) → (P 505) → False)
    (c29 : (P 123) → (P 313) → (P 505) → False)
    (c30 : (P 134) → (P 368) → (P 505) → False)
    (c31 : (P 198) → (P 286) → (P 396) → False)
    (c32 : (P 209) → (P 341) → (P 396) → False)
    (c33 : (P 277) → (P 361) → (P 484) → False)
    (c34 : (P 277) → (P 362) → (P 493) → False)
    (c35 : (P 277) → (P 363) → (P 495) → False)
    (c36 : (P 278) → (P 368) → (P 505) → False)
    (c37 : (P 313) → (P 505) → (P 529) → False)
    (c38 : (P 322) → (P 535) → (P 557) → False)
    (c39 : (P 368) → (P 505) → (P 529) → False)
    (c40 : (P 369) → (P 514) → (P 550) → False)
    (c41 : (P 377) → (P 535) → (P 557) → False)
    (c42 : (P 505) → (P 526) → (P 541) → False)
    (c43 : (P 505) → (P 529) → (P 550) → False)
    (c44 : (P 535) → (P 557) → (P 560) → False)
    (c45 : (P 541) → (P 551) → (P 557) → False)
    (c46 : (¬ P 1) → (¬ P 106) → (¬ P 198) → (¬ P 293) → False)
    (c47 : (¬ P 1) → (¬ P 107) → (¬ P 209) → (¬ P 348) → False)
    (c48 : (¬ P 1) → (¬ P 108) → (¬ P 227) → (¬ P 439) → False)
    (c49 : (¬ P 4) → (¬ P 147) → (¬ P 431) → (¬ P 551) → False)
    (c50 : (¬ P 17) → (¬ P 225) → (¬ P 431) → (¬ P 551) → False)
    (c51 : (¬ P 17) → (¬ P 227) → (¬ P 438) → (¬ P 560) → False)
    (c52 : (¬ P 29) → (¬ P 291) → (¬ P 431) → (¬ P 551) → False)
    (c53 : (¬ P 40) → (¬ P 346) → (¬ P 431) → (¬ P 551) → False)
    (c54 : (¬ P 51) → (¬ P 400) → (¬ P 467) → (¬ P 551) → False)
    (c55 : (¬ P 142) → (¬ P 400) → (¬ P 467) → (¬ P 551) → False)
    (c56 : (¬ P 220) → (¬ P 400) → (¬ P 467) → (¬ P 551) → False)
    (c57 : (¬ P 286) → (¬ P 400) → (¬ P 467) → (¬ P 551) → False)
    (c58 : (¬ P 341) → (¬ P 400) → (¬ P 467) → (¬ P 551) → False)
    (c59 : (¬ P 400) → (¬ P 467) → (¬ P 551) → (¬ P 558) → False)
    (c60 : (¬ P 400) → (¬ P 468) → (¬ P 554) → (¬ P 560) → False)
    (c61 : (¬ P 441) → (¬ P 477) → (¬ P 507) → (¬ P 535) → False)
    (c62 : (P 583) → (P 584) → False)
    (c63 : (P 51) → (¬ P 583) → False)
    (c64 : (¬ P 1) → (¬ P 106) → (¬ P 199) → (¬ P 584) → False)
    (c65 : (¬ P 1) → (¬ P 107) → (¬ P 210) → (¬ P 584) → False)
    (c66 : (P 585) → (P 586) → False)
    (c67 : (¬ P 1) → (¬ P 110) → (¬ P 586) → False)
    (c68 : (¬ P 3) → (¬ P 133) → (¬ P 586) → False)
    (c69 : (¬ P 16) → (¬ P 211) → (¬ P 586) → False)
    (c70 : (P 51) → (P 396) → (¬ P 585) → False)
    (c71 : (P 589) → (P 590) → False)
    (c72 : (¬ P 2) → (¬ P 123) → (¬ P 590) → False)
    (c73 : (P 16) → (P 212) → (¬ P 589) → False)
    (c74 : (P 657) → (P 658) → False)
    (c75 : (P 659) → (P 660) → False)
    (c76 : (P 110) → (P 242) → (¬ P 657) → False)
    (c77 : (¬ P 124) → (¬ P 321) → (¬ P 658) → False)
    (c78 : (¬ P 135) → (¬ P 376) → (¬ P 658) → False)
    (c79 : (P 147) → (¬ P 659) → False)
    (c80 : (¬ P 161) → (¬ P 477) → (¬ P 506) → (¬ P 660) → False)
    (c81 : (P 693) → (P 694) → False)
    (c82 : (¬ P 197) → (¬ P 277) → (¬ P 694) → False)
    (c83 : (P 220) → (P 396) → (¬ P 693) → False)
    (c84 : (P 709) → (P 710) → False)
    (c85 : (P 711) → (P 712) → False)
    (c86 : (P 199) → (P 300) → (¬ P 709) → False)
    (c87 : (P 210) → (P 355) → (¬ P 709) → False)
    (c88 : (¬ P 247) → (¬ P 506) → (¬ P 710) → False)
    (c89 : (P 225) → (¬ P 711) → False)
    (c90 : (¬ P 211) → (¬ P 361) → (¬ P 485) → (¬ P 712) → False)
    (c91 : (¬ P 211) → (¬ P 362) → (¬ P 490) → (¬ P 712) → False)
    (c92 : (¬ P 212) → (¬ P 368) → (¬ P 506) → (¬ P 712) → False)
    (c93 : (¬ P 239) → (¬ P 477) → (¬ P 506) → (¬ P 712) → False)
    (c94 : (P 719) → (P 720) → False)
    (c95 : (P 227) → (¬ P 719) → False)
    (c96 : (¬ P 200) → (¬ P 308) → (¬ P 496) → (¬ P 720) → False)
    (c97 : (¬ P 211) → (¬ P 363) → (¬ P 496) → (¬ P 720) → False)
    (c98 : (¬ P 211) → (¬ P 364) → (¬ P 499) → (¬ P 720) → False)
    (c99 : (¬ P 242) → (¬ P 495) → (¬ P 551) → (¬ P 720) → False)
    (c100 : (P 757) → (P 758) → False)
    (c101 : (P 759) → (P 760) → False)
    (c102 : (P 277) → (P 363) → (¬ P 757) → False)
    (c103 : (¬ P 313) → (¬ P 506) → (¬ P 758) → False)
    (c104 : (¬ P 320) → (¬ P 526) → (¬ P 758) → False)
    (c105 : (P 291) → (¬ P 759) → False)
    (c106 : (¬ P 278) → (¬ P 368) → (¬ P 506) → (¬ P 760) → False)
    (c107 : (¬ P 278) → (¬ P 369) → (¬ P 511) → (¬ P 760) → False)
    (c108 : (¬ P 279) → (¬ P 375) → (¬ P 526) → (¬ P 760) → False)
    (c109 : (¬ P 305) → (¬ P 477) → (¬ P 506) → (¬ P 760) → False)
    (c110 : (P 761) → (P 762) → False)
    (c111 : (P 277) → (P 364) → (¬ P 761) → False)
    (c112 : (¬ P 279) → (¬ P 377) → (¬ P 762) → False)
    (c113 : (P 308) → (P 495) → (¬ P 761) → False)
    (c114 : (¬ P 313) → (¬ P 507) → (¬ P 762) → False)
    (c115 : (P 767) → (P 768) → False)
    (c116 : (P 293) → (¬ P 767) → False)
    (c117 : (¬ P 300) → (¬ P 467) → (¬ P 551) → (¬ P 768) → False)
    (c118 : (P 803) → (P 804) → False)
    (c119 : (P 346) → (¬ P 803) → False)
    (c120 : (¬ P 360) → (¬ P 477) → (¬ P 506) → (¬ P 804) → False)
    (c121 : (P 811) → (P 812) → False)
    (c122 : (P 348) → (¬ P 811) → False)
    (c123 : (¬ P 355) → (¬ P 467) → (¬ P 551) → (¬ P 812) → False)
    (c124 : (P 843) → (P 844) → False)
    (c125 : (P 400) → (¬ P 843) → False)
    (c126 : (¬ P 405) → (¬ P 477) → (¬ P 506) → (¬ P 844) → False)
    (c127 : (P 847) → (P 848) → False)
    (c128 : (P 431) → (¬ P 847) → False)
    (c129 : (¬ P 405) → (¬ P 477) → (¬ P 507) → (¬ P 848) → False)
    (c130 : (P 855) → (P 856) → False)
    (c131 : (P 438) → (¬ P 855) → False)
    (c132 : (¬ P 405) → (¬ P 478) → (¬ P 514) → (¬ P 856) → False)
    (c133 : (¬ P 406) → (¬ P 484) → (¬ P 529) → (¬ P 856) → False)
    (c134 : (P 859) → (P 860) → False)
    (c135 : (P 439) → (¬ P 859) → False)
    (c136 : (¬ P 407) → (¬ P 493) → (¬ P 550) → (¬ P 860) → False)
    (c137 : (P 883) → (P 884) → False)
    (c138 : (P 467) → (¬ P 883) → False)
    (c139 : (¬ P 441) → (¬ P 477) → (¬ P 507) → (¬ P 884) → False)
    (c140 : (P 913) → (P 914) → False)
    (c141 : (¬ P 477) → (¬ P 507) → (¬ P 914) → False)
    (c142 : (P 485) → (P 531) → (¬ P 913) → False)
    (c143 : (P 921) → (P 922) → False)
    (c144 : (¬ P 478) → (¬ P 514) → (¬ P 922) → False)
    (c145 : (¬ P 484) → (¬ P 529) → (¬ P 922) → False)
    (c146 : (P 496) → (P 554) → (¬ P 921) → False)
    (c147 : (P 925) → (P 926) → False)
    (c148 : (¬ P 493) → (¬ P 550) → (¬ P 926) → False)
    (c149 : (P 499) → (P 558) → (¬ P 925) → False)
    (c150 : (P 977) → (P 978) → False)
    (c151 : (¬ P 529) → (¬ P 550) → (¬ P 978) → False)
    (c152 : (P 535) → (P 558) → (¬ P 977) → False)
    (c153 : (P 441) → False)
    (c154 : (P 477) → False)
    (c155 : (¬ P 396) → False)
    (c156 : (¬ P 505) → False)
    (c157 : (¬ P 557) → False)
    (c158 : (¬ P 541) → False)
    (c159 : (P 1) → False)
    (c160 : (P 405) → False)
    (c161 : (P 507) → False)
    : False :=
  have c162 : (P 480) → False :=
    fun z0 =>
    have u0 : (¬ P 477) := fun x => c154 x
    have u1 : (¬ P 507) := fun x => c161 x
    c9 u0 z0 u1
  have c163 : (¬ P 535) → False :=
    fun z0 =>
    have u0 : (¬ P 477) := fun x => c154 x
    have u1 : (¬ P 507) := fun x => c161 x
    have u2 : (¬ P 441) := fun x => c153 x
    c61 u2 u0 u1 z0
  have c164 : (¬ P 884) → False :=
    fun z0 =>
    have u0 : (¬ P 477) := fun x => c154 x
    have u1 : (¬ P 507) := fun x => c161 x
    have u2 : (¬ P 441) := fun x => c153 x
    c139 u2 u0 u1 z0
  have c165 : (P 526) → False :=
    fun z0 =>
    have u0 : (P 505) := Classical.byContradiction (fun x => c156 x)
    have u1 : (P 541) := Classical.byContradiction (fun x => c158 x)
    c42 u0 z0 u1
  have c166 : (P 551) → False :=
    fun z0 =>
    have u0 : (P 541) := Classical.byContradiction (fun x => c158 x)
    have u1 : (P 557) := Classical.byContradiction (fun x => c157 x)
    c45 u0 z0 u1
  have c167 : (P 406) → False :=
    fun z0 =>
    have u0 : (¬ P 405) := fun x => c160 x
    have u1 : (¬ P 477) := fun x => c154 x
    c6 u0 z0 u1
  have c168 : (¬ P 848) → False :=
    fun z0 =>
    have u0 : (¬ P 405) := fun x => c160 x
    have u1 : (¬ P 507) := fun x => c161 x
    have u2 : (¬ P 477) := fun x => c154 x
    c129 u0 u2 u1 z0
  have c169 : (P 512) → False :=
    fun z0 =>
    have u0 : (¬ P 507) := fun x => c161 x
    have u1 : (P 505) := Classical.byContradiction (fun x => c156 x)
    c12 u1 u0 z0
  have c170 : (¬ P 914) → False :=
    fun z0 =>
    have u0 : (¬ P 507) := fun x => c161 x
    have u1 : (¬ P 477) := fun x => c154 x
    c141 u1 u0 z0
  have c171 : (P 491) → False :=
    fun z0 =>
    have u0 : (¬ P 480) := fun x => c162 x
    have u1 : (¬ P 512) := fun x => c169 x
    c10 u0 z0 u1
  have c172 : (¬ P 531) → False :=
    fun z0 =>
    have u0 : (P 535) := Classical.byContradiction (fun x => c163 x)
    have u1 : (¬ P 551) := fun x => c166 x
    c15 z0 u0 u1
  have c173 : (P 322) → False :=
    fun z0 =>
    have u0 : (P 535) := Classical.byContradiction (fun x => c163 x)
    have u1 : (P 557) := Classical.byContradiction (fun x => c157 x)
    c38 z0 u0 u1
  have c174 : (P 377) → False :=
    fun z0 =>
    have u0 : (P 535) := Classical.byContradiction (fun x => c163 x)
    have u1 : (P 557) := Classical.byContradiction (fun x => c157 x)
    c41 z0 u0 u1
  have c175 : (P 560) → False :=
    fun z0 =>
    have u0 : (P 535) := Classical.byContradiction (fun x => c163 x)
    have u1 : (P 557) := Classical.byContradiction (fun x => c157 x)
    c44 u0 u1 z0
  have c176 : (P 883) → False :=
    fun z0 =>
    have u0 : (P 884) := Classical.byContradiction (fun x => c164 x)
    c137 z0 u0
  have c177 : (P 847) → False :=
    fun z0 =>
    have u0 : (P 848) := Classical.byContradiction (fun x => c168 x)
    c127 z0 u0
  have c178 : (P 511) → False :=
    fun z0 =>
    have u0 : (¬ P 512) := fun x => c169 x
    have u1 : (P 541) := Classical.byContradiction (fun x => c158 x)
    c14 z0 u0 u1
  have c179 : (P 913) → False :=
    fun z0 =>
    have u0 : (P 914) := Classical.byContradiction (fun x => c170 x)
    c140 z0 u0
  have c180 : (P 490) → False :=
    fun z0 =>
    have u0 : (¬ P 491) := fun x => c171 x
    have u1 : (P 541) := Classical.byContradiction (fun x => c158 x)
    c11 z0 u0 u1
  have c181 : (P 485) → False :=
    fun z0 =>
    have u0 : (P 531) := Classical.byContradiction (fun x => c172 x)
    have u1 : (¬ P 913) := fun x => c179 x
    c142 z0 u0 u1
  have c182 : (P 506) → False :=
    fun z0 =>
    have u0 : (P 531) := Classical.byContradiction (fun x => c172 x)
    have u1 : (¬ P 507) := fun x => c161 x
    c13 z0 u1 u0
  have c183 : (P 321) → False :=
    fun z0 =>
    have u0 : (¬ P 322) := fun x => c173 x
    have u1 : (P 531) := Classical.byContradiction (fun x => c172 x)
    c4 z0 u0 u1
  have c184 : (P 376) → False :=
    fun z0 =>
    have u0 : (¬ P 377) := fun x => c174 x
    have u1 : (P 531) := Classical.byContradiction (fun x => c172 x)
    c5 z0 u0 u1
  have c185 : (P 467) → False :=
    fun z0 =>
    have u0 : (¬ P 883) := fun x => c176 x
    c138 z0 u0
  have c186 : (P 431) → False :=
    fun z0 =>
    have u0 : (¬ P 847) := fun x => c177 x
    c128 z0 u0
  have c187 : (¬ P 844) → False :=
    fun z0 =>
    have u0 : (¬ P 506) := fun x => c182 x
    have u1 : (¬ P 477) := fun x => c154 x
    have u2 : (¬ P 405) := fun x => c160 x
    c126 u2 u1 u0 z0
  have c188 : (P 468) → False :=
    fun z0 =>
    have u0 : (¬ P 467) := fun x => c185 x
    have u1 : (¬ P 551) := fun x => c166 x
    c8 u0 z0 u1
  have c189 : (P 843) → False :=
    fun z0 =>
    have u0 : (P 844) := Classical.byContradiction (fun x => c187 x)
    c124 z0 u0
  have c190 : (P 400) → False :=
    fun z0 =>
    have u0 : (¬ P 843) := fun x => c189 x
    c125 z0 u0
  have c191 : (¬ P 51) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 467) := fun x => c185 x
    have u2 : (¬ P 551) := fun x => c166 x
    c54 z0 u0 u1 u2
  have c192 : (¬ P 142) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 467) := fun x => c185 x
    have u2 : (¬ P 551) := fun x => c166 x
    c55 z0 u0 u1 u2
  have c193 : (¬ P 220) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 467) := fun x => c185 x
    have u2 : (¬ P 551) := fun x => c166 x
    c56 z0 u0 u1 u2
  have c194 : (¬ P 286) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 467) := fun x => c185 x
    have u2 : (¬ P 551) := fun x => c166 x
    c57 z0 u0 u1 u2
  have c195 : (¬ P 341) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 467) := fun x => c185 x
    have u2 : (¬ P 551) := fun x => c166 x
    c58 z0 u0 u1 u2
  have c196 : (¬ P 558) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 551) := fun x => c166 x
    have u2 : (¬ P 467) := fun x => c185 x
    c59 u0 u2 u1 z0
  have c197 : (¬ P 554) → False :=
    fun z0 =>
    have u0 : (¬ P 400) := fun x => c190 x
    have u1 : (¬ P 468) := fun x => c188 x
    have u2 : (¬ P 560) := fun x => c175 x
    c60 u0 u1 z0 u2
  have c198 : (¬ P 583) → False :=
    fun z0 =>
    have u0 : (P 51) := Classical.byContradiction (fun x => c191 x)
    c63 u0 z0
  have c199 : (¬ P 585) → False :=
    fun z0 =>
    have u0 : (P 51) := Classical.byContradiction (fun x => c191 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c70 u0 u1 z0
  have c200 : (P 4) → False :=
    fun z0 =>
    have u0 : (P 142) := Classical.byContradiction (fun x => c192 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c18 z0 u0 u1
  have c201 : (P 17) → False :=
    fun z0 =>
    have u0 : (P 220) := Classical.byContradiction (fun x => c193 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c19 z0 u0 u1
  have c202 : (P 108) → False :=
    fun z0 =>
    have u0 : (P 220) := Classical.byContradiction (fun x => c193 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c26 z0 u0 u1
  have c203 : (¬ P 693) → False :=
    fun z0 =>
    have u0 : (P 220) := Classical.byContradiction (fun x => c193 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c83 u0 u1 z0
  have c204 : (P 29) → False :=
    fun z0 =>
    have u0 : (P 286) := Classical.byContradiction (fun x => c194 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c20 z0 u0 u1
  have c205 : (P 198) → False :=
    fun z0 =>
    have u0 : (P 286) := Classical.byContradiction (fun x => c194 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c31 z0 u0 u1
  have c206 : (P 40) → False :=
    fun z0 =>
    have u0 : (P 341) := Classical.byContradiction (fun x => c195 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c21 z0 u0 u1
  have c207 : (P 209) → False :=
    fun z0 =>
    have u0 : (P 341) := Classical.byContradiction (fun x => c195 x)
    have u1 : (P 396) := Classical.byContradiction (fun x => c155 x)
    c32 z0 u0 u1
  have c208 : (¬ P 977) → False :=
    fun z0 =>
    have u0 : (P 558) := Classical.byContradiction (fun x => c196 x)
    have u1 : (P 535) := Classical.byContradiction (fun x => c163 x)
    c152 u1 u0 z0
  have c209 : (P 584) → False :=
    fun z0 =>
    have u0 : (P 583) := Classical.byContradiction (fun x => c198 x)
    c62 u0 z0
  have c210 : (P 586) → False :=
    fun z0 =>
    have u0 : (P 585) := Classical.byContradiction (fun x => c199 x)
    c66 u0 z0
  have c211 : (¬ P 147) → False :=
    fun z0 =>
    have u0 : (¬ P 4) := fun x => c200 x
    have u1 : (¬ P 431) := fun x => c186 x
    have u2 : (¬ P 551) := fun x => c166 x
    c49 u0 z0 u1 u2
  have c212 : (¬ P 225) → False :=
    fun z0 =>
    have u0 : (¬ P 17) := fun x => c201 x
    have u1 : (¬ P 431) := fun x => c186 x
    have u2 : (¬ P 551) := fun x => c166 x
    c50 u0 z0 u1 u2
  have c213 : (P 694) → False :=
    fun z0 =>
    have u0 : (P 693) := Classical.byContradiction (fun x => c203 x)
    c81 u0 z0
  have c214 : (¬ P 291) → False :=
    fun z0 =>
    have u0 : (¬ P 29) := fun x => c204 x
    have u1 : (¬ P 431) := fun x => c186 x
    have u2 : (¬ P 551) := fun x => c166 x
    c52 u0 z0 u1 u2
  have c215 : (¬ P 346) → False :=
    fun z0 =>
    have u0 : (¬ P 40) := fun x => c206 x
    have u1 : (¬ P 431) := fun x => c186 x
    have u2 : (¬ P 551) := fun x => c166 x
    c53 u0 z0 u1 u2
  have c216 : (P 978) → False :=
    fun z0 =>
    have u0 : (P 977) := Classical.byContradiction (fun x => c208 x)
    c150 u0 z0
  have c217 : (¬ P 110) → False :=
    fun z0 =>
    have u0 : (¬ P 586) := fun x => c210 x
    have u1 : (¬ P 1) := fun x => c159 x
    c67 u1 z0 u0
  have c218 : (¬ P 659) → False :=
    fun z0 =>
    have u0 : (P 147) := Classical.byContradiction (fun x => c211 x)
    c79 u0 z0
  have c219 : (¬ P 711) → False :=
    fun z0 =>
    have u0 : (P 225) := Classical.byContradiction (fun x => c212 x)
    c89 u0 z0
  have c220 : (¬ P 759) → False :=
    fun z0 =>
    have u0 : (P 291) := Classical.byContradiction (fun x => c214 x)
    c105 u0 z0
  have c221 : (¬ P 803) → False :=
    fun z0 =>
    have u0 : (P 346) := Classical.byContradiction (fun x => c215 x)
    c119 u0 z0
  have c222 : (P 660) → False :=
    fun z0 =>
    have u0 : (P 659) := Classical.byContradiction (fun x => c218 x)
    c75 u0 z0
  have c223 : (P 712) → False :=
    fun z0 =>
    have u0 : (P 711) := Classical.byContradiction (fun x => c219 x)
    c85 u0 z0
  have c224 : (P 760) → False :=
    fun z0 =>
    have u0 : (P 759) := Classical.byContradiction (fun x => c220 x)
    c101 u0 z0
  have c225 : (P 804) → False :=
    fun z0 =>
    have u0 : (P 803) := Classical.byContradiction (fun x => c221 x)
    c118 u0 z0
  have c226 : (¬ P 161) → False :=
    fun z0 =>
    have u0 : (¬ P 660) := fun x => c222 x
    have u1 : (¬ P 477) := fun x => c154 x
    have u2 : (¬ P 506) := fun x => c182 x
    c80 z0 u1 u2 u0
  have c227 : (¬ P 239) → False :=
    fun z0 =>
    have u0 : (¬ P 712) := fun x => c223 x
    have u1 : (¬ P 477) := fun x => c154 x
    have u2 : (¬ P 506) := fun x => c182 x
    c93 z0 u1 u2 u0
  have c228 : (¬ P 305) → False :=
    fun z0 =>
    have u0 : (¬ P 760) := fun x => c224 x
    have u1 : (¬ P 477) := fun x => c154 x
    have u2 : (¬ P 506) := fun x => c182 x
    c109 z0 u1 u2 u0
  have c229 : (¬ P 360) → False :=
    fun z0 =>
    have u0 : (¬ P 804) := fun x => c225 x
    have u1 : (¬ P 477) := fun x => c154 x
    have u2 : (¬ P 506) := fun x => c182 x
    c120 z0 u1 u2 u0
  have c230 : (¬ P 111) → False :=
    fun z0 =>
    have u0 : (P 161) := Classical.byContradiction (fun x => c226 x)
    have u1 : (P 110) := Classical.byContradiction (fun x => c217 x)
    c1 u1 z0 u0
  have c231 : (P 478) → False :=
    fun z0 =>
    have u0 : (P 239) := Classical.byContradiction (fun x => c227 x)
    have u1 : (P 110) := Classical.byContradiction (fun x => c217 x)
    c27 u1 u0 z0
  have c232 : (P 247) → False :=
    fun z0 =>
    have u0 : (P 111) := Classical.byContradiction (fun x => c230 x)
    have u1 : (P 505) := Classical.byContradiction (fun x => c156 x)
    c28 u0 z0 u1
  have c233 : (P 407) → False :=
    fun z0 =>
    have u0 : (¬ P 478) := fun x => c231 x
    have u1 : (¬ P 405) := fun x => c160 x
    c7 u1 z0 u0
  have c234 : (¬ P 710) → False :=
    fun z0 =>
    have u0 : (¬ P 247) := fun x => c232 x
    have u1 : (¬ P 506) := fun x => c182 x
    c88 u0 u1 z0
  have c235 : (P 709) → False :=
    fun z0 =>
    have u0 : (P 710) := Classical.byContradiction (fun x => c234 x)
    c84 z0 u0
  have c236 : (¬ P 278) → (P 514) → False :=
    fun z0 z1 =>
    have u0 : (¬ P 506) := fun x => c182 x
    have u1 : (¬ P 760) := fun x => c224 x
    have u2 : (¬ P 511) := fun x => c178 x
    have u3 : (P 505) := Classical.byContradiction (fun x => c156 x)
    have u4 : (¬ P 978) := fun x => c216 x
    have u5 : (P 368) := Classical.byContradiction (fun x => c106 z0 x u0 u1)
    have u6 : (P 369) := Classical.byContradiction (fun x => c107 z0 x u2 u1)
    have u7 : (¬ P 529) := fun x => c39 u5 u3 x
    have u8 : (¬ P 550) := fun x => c40 u6 z1 x
    c151 u7 u8 u4
  have c237 : (¬ P 211) → (¬ P 550) → (P 277) → False :=
    fun z0 z1 z2 =>
    have u0 : (¬ P 978) := fun x => c216 x
    have u1 : (P 505) := Classical.byContradiction (fun x => c156 x)
    have u2 : (¬ P 507) := fun x => c161 x
    have u3 : (¬ P 712) := fun x => c223 x
    have u4 : (¬ P 490) := fun x => c180 x
    have u5 : (¬ P 407) := fun x => c233 x
    have u6 : (P 558) := Classical.byContradiction (fun x => c196 x)
    have u7 : (¬ P 108) := fun x => c202 x
    have u8 : (¬ P 1) := fun x => c159 x
    have u9 : (P 529) := Classical.byContradiction (fun x => c151 x z1 u0)
    have u10 : (¬ P 313) := fun x => c37 x u1 u9
    have u11 : (P 762) := Classical.byContradiction (fun x => c114 u10 u2 x)
    have u12 : (¬ P 761) := fun x => c110 x u11
    have u13 : (¬ P 364) := fun x => c111 z2 x u12
    have u14 : (P 362) := Classical.byContradiction (fun x => c91 z0 x u4 u3)
    have u15 : (¬ P 493) := fun x => c34 z2 u14 x
    have u16 : (P 926) := Classical.byContradiction (fun x => c148 u15 z1 x)
    have u17 : (P 860) := Classical.byContradiction (fun x => c136 u5 u15 z1 x)
    have u18 : (¬ P 925) := fun x => c147 x u16
    have u19 : (¬ P 859) := fun x => c134 x u17
    have u20 : (¬ P 499) := fun x => c149 x u6 u18
    have u21 : (¬ P 439) := fun x => c135 x u19
    have u22 : (P 720) := Classical.byContradiction (fun x => c98 z0 u13 u20 x)
    have u23 : (P 227) := Classical.byContradiction (fun x => c48 u8 u7 x u21)
    have u24 : (¬ P 719) := fun x => c94 x u22
    c95 u23 u24
  have c238 : (¬ P 107) → False :=
    fun z0 =>
    have u0 : (¬ P 209) := fun x => c207 x
    have u1 : (¬ P 584) := fun x => c209 x
    have u2 : (¬ P 1) := fun x => c159 x
    have u3 : (¬ P 709) := fun x => c235 x
    have u4 : (¬ P 467) := fun x => c185 x
    have u5 : (¬ P 551) := fun x => c166 x
    have u6 : (P 348) := Classical.byContradiction (fun x => c47 u2 z0 u0 x)
    have u7 : (P 210) := Classical.byContradiction (fun x => c65 u2 z0 x u1)
    have u8 : (P 811) := Classical.byContradiction (fun x => c122 u6 x)
    have u9 : (¬ P 355) := fun x => c87 u7 x u3
    have u10 : (¬ P 812) := fun x => c121 u8 x
    c123 u9 u4 u5 u10
  have c239 : (P 211) → False :=
    fun z0 =>
    have u0 : (P 107) := Classical.byContradiction (fun x => c238 x)
    have u1 : (P 360) := Classical.byContradiction (fun x => c229 x)
    c25 u0 z0 u1
  have c240 : (¬ P 16) → False :=
    fun z0 =>
    have u0 : (¬ P 211) := fun x => c239 x
    have u1 : (¬ P 586) := fun x => c210 x
    c69 z0 u0 u1
  have c241 : (¬ P 361) → False :=
    fun z0 =>
    have u0 : (¬ P 211) := fun x => c239 x
    have u1 : (¬ P 485) := fun x => c181 x
    have u2 : (¬ P 712) := fun x => c223 x
    c90 u0 z0 u1 u2
  have c242 : (P 277) → False :=
    fun z0 =>
    have u0 : (P 305) := Classical.byContradiction (fun x => c228 x)
    have u1 : (¬ P 712) := fun x => c223 x
    have u2 : (P 16) := Classical.byContradiction (fun x => c240 x)
    have u3 : (P 361) := Classical.byContradiction (fun x => c241 x)
    have u4 : (¬ P 406) := fun x => c167 x
    have u5 : (P 554) := Classical.byContradiction (fun x => c197 x)
    have u6 : (¬ P 560) := fun x => c175 x
    have u7 : (¬ P 17) := fun x => c201 x
    have u8 : (¬ P 211) := fun x => c239 x
    have u9 : (¬ P 551) := fun x => c166 x
    have u10 : (P 110) := Classical.byContradiction (fun x => c217 x)
    have u11 : (¬ P 526) := fun x => c165 x
    have u12 : (¬ P 506) := fun x => c182 x
    have u13 : (P 505) := Classical.byContradiction (fun x => c156 x)
    have u14 : (¬ P 321) := fun x => c183 x
    have u15 : (P 278) := Classical.byContradiction (fun x => c3 z0 x u0)
    have u16 : (¬ P 368) := fun x => c36 u15 x u13
    have u17 : (P 212) := Classical.byContradiction (fun x => c92 x u16 u12 u1)
    have u18 : (P 550) := Classical.byContradiction (fun x => c237 u8 x z0)
    have u19 : (P 589) := Classical.byContradiction (fun x => c73 u2 u17 x)
    have u20 : (¬ P 484) := fun x => c33 z0 u3 x
    have u21 : (¬ P 529) := fun x => c43 u13 x u18
    have u22 : (¬ P 590) := fun x => c71 u19 x
    have u23 : (P 856) := Classical.byContradiction (fun x => c133 u4 u20 u21 x)
    have u24 : (P 922) := Classical.byContradiction (fun x => c145 u20 u21 x)
    have u25 : (¬ P 855) := fun x => c130 x u23
    have u26 : (¬ P 921) := fun x => c143 x u24
    have u27 : (¬ P 438) := fun x => c131 x u25
    have u28 : (¬ P 496) := fun x => c146 x u5 u26
    have u29 : (P 227) := Classical.byContradiction (fun x => c51 u7 x u27 u6)
    have u30 : (P 719) := Classical.byContradiction (fun x => c95 u29 x)
    have u31 : (¬ P 720) := fun x => c94 u30 x
    have u32 : (P 363) := Classical.byContradiction (fun x => c97 u8 x u28 u31)
    have u33 : (¬ P 495) := fun x => c35 z0 u32 x
    have u34 : (P 757) := Classical.byContradiction (fun x => c102 z0 u32 x)
    have u35 : (P 242) := Classical.byContradiction (fun x => c99 x u33 u9 u31)
    have u36 : (¬ P 758) := fun x => c100 u34 x
    have u37 : (P 657) := Classical.byContradiction (fun x => c76 u10 u35 x)
    have u38 : (P 320) := Classical.byContradiction (fun x => c104 x u11 u36)
    have u39 : (P 313) := Classical.byContradiction (fun x => c103 x u12 u36)
    have u40 : (¬ P 658) := fun x => c74 u37 x
    have u41 : (¬ P 123) := fun x => c29 x u39 u13
    have u42 : (P 124) := Classical.byContradiction (fun x => c77 x u14 u40)
    have u43 : (P 2) := Classical.byContradiction (fun x => c72 x u41 u22)
    c16 u43 u42 u38
  have c243 : (¬ P 197) → False :=
    fun z0 =>
    have u0 : (¬ P 277) := fun x => c242 x
    have u1 : (¬ P 694) := fun x => c213 x
    c82 z0 u0 u1
  have c244 : (P 106) → (¬ P 720) → False :=
    fun z0 z1 =>
    have u0 : (P 305) := Classical.byContradiction (fun x => c228 x)
    have u1 : (P 197) := Classical.byContradiction (fun x => c243 x)
    have u2 : (¬ P 506) := fun x => c182 x
    have u3 : (¬ P 760) := fun x => c224 x
    have u4 : (¬ P 526) := fun x => c165 x
    have u5 : (¬ P 377) := fun x => c174 x
    have u6 : (P 505) := Classical.byContradiction (fun x => c156 x)
    have u7 : (¬ P 478) := fun x => c231 x
    have u8 : (P 161) := Classical.byContradiction (fun x => c226 x)
    have u9 : (¬ P 586) := fun x => c210 x
    have u10 : (P 554) := Classical.byContradiction (fun x => c197 x)
    have u11 : (¬ P 376) := fun x => c184 x
    have u12 : (¬ P 551) := fun x => c166 x
    have u13 : (P 110) := Classical.byContradiction (fun x => c217 x)
    have u14 : (¬ P 200) := fun x => c24 z0 x u0
    have u15 : (¬ P 278) := fun x => c22 z0 u1 x
    have u16 : (¬ P 279) := fun x => c23 z0 u1 x
    have u17 : (P 368) := Classical.byContradiction (fun x => c106 u15 x u2 u3)
    have u18 : (¬ P 514) := fun x => c236 u15 x
    have u19 : (P 375) := Classical.byContradiction (fun x => c108 u16 x u4 u3)
    have u20 : (P 762) := Classical.byContradiction (fun x => c112 u16 u5 x)
    have u21 : (¬ P 134) := fun x => c30 x u17 u6
    have u22 : (P 922) := Classical.byContradiction (fun x => c144 u7 u18 x)
    have u23 : (¬ P 761) := fun x => c110 x u20
    have u24 : (¬ P 133) := fun x => c2 x u21 u8
    have u25 : (¬ P 921) := fun x => c143 x u22
    have u26 : (P 3) := Classical.byContradiction (fun x => c68 x u24 u9)
    have u27 : (¬ P 496) := fun x => c146 x u10 u25
    have u28 : (¬ P 135) := fun x => c17 u26 x u19
    have u29 : (P 308) := Classical.byContradiction (fun x => c96 u14 x u27 z1)
    have u30 : (P 658) := Classical.byContradiction (fun x => c78 u28 u11 x)
    have u31 : (¬ P 495) := fun x => c113 u29 x u23
    have u32 : (¬ P 657) := fun x => c74 x u30
    have u33 : (P 242) := Classical.byContradiction (fun x => c99 x u31 u12 z1)
    c76 u13 u33 u32
  have c245 : (¬ P 106) → False :=
    fun z0 =>
    have u0 : (¬ P 198) := fun x => c205 x
    have u1 : (¬ P 584) := fun x => c209 x
    have u2 : (¬ P 1) := fun x => c159 x
    have u3 : (¬ P 709) := fun x => c235 x
    have u4 : (¬ P 467) := fun x => c185 x
    have u5 : (¬ P 551) := fun x => c166 x
    have u6 : (P 293) := Classical.byContradiction (fun x => c46 u2 z0 u0 x)
    have u7 : (P 199) := Classical.byContradiction (fun x => c64 u2 z0 x u1)
    have u8 : (P 767) := Classical.byContradiction (fun x => c116 u6 x)
    have u9 : (¬ P 300) := fun x => c86 u7 x u3
    have u10 : (¬ P 768) := fun x => c115 u8 x
    c117 u9 u4 u5 u10
  have c246 : (P 278) → False :=
    fun z0 =>
    have u0 : (P 106) := Classical.byContradiction (fun x => c245 x)
    have u1 : (P 197) := Classical.byContradiction (fun x => c243 x)
    c22 u0 u1 z0
  have c247 : (¬ P 720) → False :=
    fun z0 =>
    have u0 : (P 106) := Classical.byContradiction (fun x => c245 x)
    c244 u0 z0
  have c248 : (P 514) → False :=
    fun z0 =>
    have u0 : (¬ P 278) := fun x => c246 x
    c236 u0 z0
  have c249 : (P 719) → False :=
    fun z0 =>
    have u0 : (P 720) := Classical.byContradiction (fun x => c247 x)
    c94 z0 u0
  have c250 : (¬ P 856) → False :=
    fun z0 =>
    have u0 : (¬ P 514) := fun x => c248 x
    have u1 : (¬ P 405) := fun x => c160 x
    have u2 : (¬ P 478) := fun x => c231 x
    c132 u1 u2 u0 z0
  have c251 : (P 227) → False :=
    fun z0 =>
    have u0 : (¬ P 719) := fun x => c249 x
    c95 z0 u0
  have c252 : (P 855) → False :=
    fun z0 =>
    have u0 : (P 856) := Classical.byContradiction (fun x => c250 x)
    c130 z0 u0
  have c253 : (¬ P 438) → False :=
    fun z0 =>
    have u0 : (¬ P 227) := fun x => c251 x
    have u1 : (¬ P 17) := fun x => c201 x
    have u2 : (¬ P 560) := fun x => c175 x
    c51 u1 u0 z0 u2
  have c254 : False :=
    have u0 : (P 438) := Classical.byContradiction (fun x => c253 x)
    have u1 : (¬ P 855) := fun x => c252 x
    c131 u0 u1
  c254
#print axioms unsat
end W40Leaf
