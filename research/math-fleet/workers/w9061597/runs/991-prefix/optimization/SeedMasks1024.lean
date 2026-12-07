import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

-- Credit: @tharunekam. The registered Fermat evaluator is due to @astandrik.
namespace Prefix991.SeedMasks

open private FastSharp.keepLit FastSharp.runOf FastSharp.kOf FastSharp.leafF FastSharp.maxF FastSharp.cdivF FastSharp.sel FastSharp.jump FastSharp.K FastSharp.memState FastSharp.body FastSharp.sortCands FastSharp.minF FastSharp.findEnd FastSharp.lenL TernaryCheck.Cand from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

noncomputable section

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private abbrev sel {α : Sort u} (b : Bool) (yes no : α) : α :=
  Bool.rec (motive := fun _ => α) no yes b

private inductive Seeds where
  | empty
  | node (key value : Nat) (left right : Seeds)

private def Seeds.get (m : Nat) (t : Seeds) : Nat :=
  Seeds.rec (motive := fun _ => Nat) 0 (fun k v _ _ il ir =>
    sel (Nat.blt m k) il (sel (Nat.beq m k) v ir)) t

private def rowOK (m maskCode : Nat) : Bool :=
  (List.range 89).all (fun k => if 2^k*m ≤ 2^88+1 then
    Nat.testBit (maskCode-1) k == FastSharp.keepLit (2^k*m-1) else true)

private def Seeds.valid : Seeds → Bool
  | .empty => true
  | .node k v l r => rowOK k v && l.valid && r.valid

private theorem Seeds.get_valid (tree : Seeds) (m : Nat) (good : tree.valid = true)
    (found : Seeds.get m tree ≠ 0) : rowOK m (Seeds.get m tree) = true := by
  induction tree with
  | empty => exact False.elim (found rfl)
  | node k v l r il ir =>
    simp only [Seeds.valid, Bool.and_eq_true] at good
    obtain ⟨⟨hk, hl⟩, hr⟩ := good
    change (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) ≠ 0 at found
    change rowOK m (sel (Nat.blt m k) (Seeds.get m l) (sel (Nat.beq m k) v (Seeds.get m r))) = true
    cases e : Nat.blt m k with
    | true =>
      rw [e] at found
      exact il hl found
    | false =>
      rw [e] at found
      cases f : Nat.beq m k with
      | true =>
        exact (Nat.eq_of_beq_eq_true f).symm ▸ hk
      | false =>
        rw [f] at found
        exact ir hr found

private def lookup (tree : Seeds) (m k r : Nat) : Bool :=
  let z := Seeds.get m tree
  if z ≠ 0 ∧ k < 89 ∧ r+1 ≤ 2^88+1 ∧ 2^k*m = r+1 then Nat.testBit (z-1) k
  else FastSharp.keepLit r

private theorem lookup_eq (tree : Seeds) (good : tree.valid = true) (m k r : Nat) :
    lookup tree m k r = FastSharp.keepLit r := by
  dsimp only [lookup]
  split
  · rename_i h
    obtain ⟨hz, hk, hr, hw⟩ := h
    have found := Seeds.get_valid tree m good hz
    have cert := List.all_eq_true.mp found k (List.mem_range.mpr hk)
    rw [if_pos (hw ▸ hr), hw, Nat.add_sub_cancel] at cert
    exact beq_iff_eq.mp cert
  · rfl

private def screen (tree : Seeds) (r : Nat) : Bool :=
  let w := Nat.add r 1
  let bit := Nat.land w (Nat.xor w r)
  lookup tree (Nat.div w bit) (Nat.log2 bit) r

private theorem screen_eq (tree : Seeds) (good : tree.valid = true) (r : Nat) :
    screen tree r = FastSharp.keepLit r := lookup_eq tree good _ _ r


private abbrev Certified := { t : Seeds // t.valid = true }

private def join (k v : Nat) (ok : rowOK k v = true) (l r : Certified) : Certified :=
  ⟨.node k v l.val r.val, by simp only [Seeds.valid, ok, l.property, r.property, Bool.and_self]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks0 : Certified := ⟨(.node 129 14167750218755359183675 (.node 43 147573952591823896705 (.node 9 9223380832949936265 (.node 3 75576346507873202997471 (.node 1 2305843011361841313 .empty .empty) .empty) (.node 23 4722366553238389395537 .empty .empty)) (.node 73 606824093048749410486401 (.node 69 604465216213411739347635 .empty .empty) (.node 127 33554433 .empty .empty))) (.node 991 140737488357385 (.node 381 604465216213273890916999 (.node 219 129 .empty .empty) (.node 989 75557863725914323484689 .empty .empty)) (.node 1531 36929516944473720995 (.node 1143 288511853276434449 .empty .empty) (.node 1679 4722366482874209665297 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks1 : Certified := ⟨(.node 4593 313594649253130027269 (.node 2973 1180591621267175506241 (.node 2921 1025 (.node 2207 80280230490260304299025 .empty .empty) (.node 2967 6917810571874206789 .empty .empty)) (.node 3139 9009948067399723 (.node 3061 8589934595 .empty .empty) (.node 4127 4296015937 .empty .empty))) (.node 6143 4672924438789 (.node 5503 524289 (.node 5461 34393294977 .empty .empty) (.node 6121 180389152899 .empty .empty)) (.node 7927 35184407740417 (.node 6277 35184372088835 .empty .empty) (.node 8191 2305845345675903139 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks2 : Certified := join 2063 4722367608859747419393 (by decide +kernel) masks0 masks1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks3 : Certified := ⟨(.node 12553 129 (.node 9271 144115327662325771 (.node 8919 295147905319207698563 (.node 8831 1074004037 .empty .empty) (.node 9183 36028801313931585 .empty .empty)) (.node 9417 38019649 (.node 9343 32769 .empty .empty) (.node 12241 137439617195 .empty .empty))) (.node 16509 583216332402067465 (.node 16381 2361183390968403986433 (.node 15823 147573952589676412937 .empty .empty) (.node 16383 5912181480091751613593 .empty .empty)) (.node 18541 36591885090988673 (.node 18363 73791480993977733249 .empty .empty) (.node 22793 18446744073709617425 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks4 : Certified := ⟨(.node 28031 1180592746893269812289 (.node 25111 8195 (.node 24571 2306405993535242273 (.node 24481 144115188075897345 .empty .empty) (.node 24573 23078700757242937353 .empty .empty)) (.node 27813 1180591621267167150081 (.node 26863 140737488357377 .empty .empty) (.node 28029 8796126576801 .empty .empty))) (.node 35327 1157495472978395141 (.node 35311 43 (.node 33023 73786976294838206529 .empty .empty) (.node 35323 36028797018964097 .empty .empty)) (.node 36857 4574038433469457 (.node 36723 158329675449349 .empty .empty) (.node 42613 141287244171273 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks5 : Certified := join 23781 65 (by decide +kernel) masks3 masks4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks6 : Certified := join 8763 18889540311242254601237 (by decide +kernel) masks2 masks5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks7 : Certified := ⟨(.node 68379 888904873697419534497 (.node 50221 537010177 (.node 48991 549757911553 (.node 48767 4616190717633495105 .empty .empty) (.node 49143 18014467254124553 .empty .empty)) (.node 65833 147573952624036710401 (.node 55623 2361759702193635590273 .empty .empty) (.node 66047 18014399600066561 .empty .empty))) (.node 73443 18014398509484097 (.node 70621 2361219410972048368291 (.node 70403 321 .empty .empty) (.node 72343 2251799813720065 .empty .empty)) (.node 73727 18014398526259457 (.node 73713 4503668351080641 .empty .empty) (.node 74167 35184374194177 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks8 : Certified := ⟨(.node 127839 27670116110564329985 (.node 125603 17180131345 (.node 100447 513 (.node 97927 144150381039976961 .empty .empty) (.node 111763 1 .empty .empty)) (.node 126569 18446744073977987089 (.node 125857 9007199254872065 .empty .empty) (.node 126583 36028797019488265 .empty .empty))) (.node 132071 1 (.node 131071 598134334423585 (.node 131063 73786976294842401793 .empty .empty) (.node 131623 1 .empty .empty)) (.node 140783 5629499551253509 (.node 140207 17660905521413 .empty .empty) (.node 141241 8724152835 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks9 : Certified := join 94207 1 (by decide +kernel) masks7 masks8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks10 : Certified := ⟨(.node 194437 513 (.node 149503 8388609 (.node 141311 1180591620717411566593 (.node 141307 590295810367329272321 .empty .empty) (.node 146891 275951665221 .empty .empty)) (.node 188393 73786976294842400769 (.node 182321 4194305 .empty .empty) (.node 190271 73786976295979057217 .empty .empty))) (.node 213233 1226104999626473473 (.node 195967 144115188075855873 (.node 195071 4194369 .empty .empty) (.node 196583 1168247885841 .empty .empty)) (.node 217029 4503601774854161 (.node 214889 18446761665895600145 .empty .empty) (.node 222501 144150923816477231 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks11 : Certified := ⟨(.node 282621 2151719019 (.node 264149 4294967297 (.node 262127 289356276058555397 (.node 262111 36902495348823425027 .empty .empty) (.node 263203 8388609 .empty .empty)) (.node 282481 2148007945 (.node 281543 4611686018427387905 .empty .empty) (.node 282487 3 .empty .empty))) (.node 340903 147576204389624317961 (.node 294911 288300744895889409 (.node 293781 36028797018963973 .empty .empty) (.node 340861 144678138062831753 .empty .empty)) (.node 364687 3 (.node 352213 2155872385 .empty .empty) (.node 376763 70369834700801 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks12 : Certified := join 223453 549890031745 (by decide +kernel) masks10 masks11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks13 : Certified := join 141289 2305843009213702147 (by decide +kernel) masks9 masks12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks14 : Certified := join 47469 65561 (by decide +kernel) masks6 masks13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks15 : Certified := ⟨(.node 398653 8796093054977 (.node 388747 1 (.node 379733 4398046511109 (.node 379707 36893769691455094789 .empty .empty) (.node 379749 457396839323649 .empty .empty)) (.node 393143 17448304641 (.node 391711 137573304323 .empty .empty) (.node 393213 1100586157057 .empty .empty))) (.node 429823 9 (.node 401749 547 (.node 401719 9223372586618978305 .empty .empty) (.node 426443 18014398577639425 .empty .empty)) (.node 446833 9223372036989026305 (.node 445001 69 .empty .empty) (.node 448439 18446744073709621249 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks16 : Certified := ⟨(.node 563063 17825797 (.node 528127 144115188075855873 (.node 524287 536870947 (.node 524221 134742017 .empty .empty) (.node 526363 1 .empty .empty)) (.node 546963 72057594038976581 (.node 528383 1099515822145 .empty .empty) (.node 560827 131073 .empty .empty))) (.node 565179 9578948128145793 (.node 564973 34359738369 (.node 563131 36072786074010113 .empty .empty) (.node 565133 70385924374545 .empty .empty)) (.node 565241 1073758209 (.node 565183 2251799814209665 .empty .empty) (.node 565247 4611686018427654145 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks17 : Certified := join 448509 8389377 (by decide +kernel) masks15 masks16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks18 : Certified := ⟨(.node 698881 34896611331 (.node 589711 9009398277997059 (.node 587563 1 (.node 585213 18518942680122130497 .empty .empty) (.node 587711 288230376151711745 .empty .empty)) (.node 644663 4398052020241 (.node 597943 8796093022209 .empty .empty) (.node 644667 18612532851777619 .empty .empty))) (.node 761087 1152991873356268613 (.node 704383 147573952589676414977 (.node 699007 33 .empty .empty) (.node 729373 147574093327164768257 .empty .empty)) (.node 780161 275951648837 (.node 777367 515 .empty .empty) (.node 780287 4402341740801 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks19 : Certified := ⟨(.node 847863 18018798837728409 (.node 786431 1 (.node 786271 33687553 (.node 783487 562958543355905 .empty .empty) (.node 786333 5497562366081 .empty .empty)) (.node 797263 148150413341988749321 (.node 797179 9223372036854776321 .empty .empty) (.node 803497 1 .empty .empty))) (.node 980099 65537 (.node 893593 36028797018963969 (.node 890003 18446744073709552721 .empty .empty) (.node 896927 1048581 .empty .empty)) (.node 1012663 147609981386695377025 (.node 1006729 2251799983686275 .empty .empty) (.node 1022583 19327418369 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks20 : Certified := join 783421 36028797053042697 (by decide +kernel) masks18 masks19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks21 : Certified := join 578671 10737418371 (by decide +kernel) masks17 masks20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks22 : Certified := ⟨(.node 1094061 2286984185774213 (.node 1048573 8390657 (.node 1048447 139267 (.node 1040257 2305843009213825025 .empty .empty) (.node 1048507 137472508419 .empty .empty)) (.node 1056553 34359738369 (.node 1052683 8796093022217 .empty .empty) (.node 1056639 158918087250065 .empty .empty))) (.node 1157341 144115737831669761 (.node 1129951 136316937 (.node 1121537 257 .empty .empty) (.node 1130289 18491780069983256609 .empty .empty)) (.node 1175133 18446761666172962049 (.node 1175123 4503599627386885 .empty .empty) (.node 1179421 38280734808473635 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks23 : Certified := ⟨(.node 1554733 129 (.node 1397761 36507361315 (.node 1195813 8388737 (.node 1186561 9223416017361969153 .empty .empty) (.node 1205247 18446744073709682965 .empty .empty)) (.node 1521983 70369012695061 (.node 1517221 144150372447944835 .empty .empty) (.node 1554607 3 .empty .empty))) (.node 1572861 36902495348855409155 (.node 1572607 8193 (.node 1566847 1 .empty .empty) (.node 1572663 72351745 .empty .empty)) (.node 1606783 129 (.node 1579089 4513529861242881 .empty .empty) (.node 1663889 17592187093009 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks24 : Certified := join 1179639 576460752320200705 (by decide +kernel) masks22 masks23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks25 : Certified := ⟨(.node 2029567 33 (.node 1793983 9 (.node 1787113 2057 (.node 1736013 18691701934165 .empty .empty) (.node 1793683 578712586476849161 .empty .empty)) (.node 2013457 144115188075864577 (.node 2009647 33 .empty .empty) (.node 2025103 147573952589676412929 .empty .empty))) (.node 2097013 9223372036854775809 (.node 2096643 4899916396726665221 (.node 2080387 9009398278004769 .empty .empty) (.node 2096893 1 .empty .empty)) (.node 2097023 4503599631568917 (.node 2097021 9241430415898575369 .empty .empty) (.node 2106613 2252349569499137 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks26 : Certified := ⟨(.node 2260967 268440577 (.node 2252321 1 (.node 2113471 562949956042793 (.node 2113149 1297036692682702979 .empty .empty) (.node 2188119 17600775983747 .empty .empty)) (.node 2259871 2344132548201840641 (.node 2259847 2306405959167115265 .empty .empty) (.node 2259967 1 .empty .empty))) (.node 2350463 288230376152760337 (.node 2350263 1153202979583557713 (.node 2332101 1077937153 .empty .empty) (.node 2350461 324822123670014113 .empty .empty)) (.node 2359293 17549 (.node 2350847 4398046516289 .empty .empty) (.node 2373247 3 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks27 : Certified := join 2112511 8201 (by decide +kernel) masks25 masks26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks28 : Certified := join 1705841 16385 (by decide +kernel) masks24 masks27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks29 : Certified := join 1022709 285736961 (by decide +kernel) masks21 masks28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks30 : Certified := join 377571 41508587052225038977 (by decide +kernel) masks14 masks29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks31 : Certified := ⟨(.node 3033451 536870913 (.node 2894711 67108865 (.node 2727223 36028797018964097 (.node 2726887 513 .empty .empty) (.node 2795521 612491782705383587 .empty .empty)) (.node 3014633 1029 (.node 2991103 576601489791780873 .empty .empty) (.node 3020187 35184407740435 .empty .empty))) (.node 3109213 1 (.node 3044347 536871457 (.node 3037989 34817 .empty .empty) (.node 3109087 1 .empty .empty)) (.node 3120517 2199023255555 (.node 3110749 8804682957475 .empty .empty) (.node 3120643 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks32 : Certified := ⟨(.node 3189181 563087392407681 (.node 3145341 2324000481676099715 (.node 3135487 2305843009213693985 (.node 3121087 1 .empty .empty) (.node 3145327 513 .empty .empty)) (.node 3145721 1073741889 (.node 3145719 140737488365571 .empty .empty) (.node 3189097 513 .empty .empty))) (.node 3438583 140737488355329 (.node 3438223 9799832789158201345 (.node 3411601 1 .empty .empty) (.node 3438569 4503599627370753 .empty .empty)) (.node 3559937 68720525333 (.node 3559683 524289 .empty .empty) (.node 3559991 1025 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks33 : Certified := join 3120771 140737488381961 (by decide +kernel) masks31 masks32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks34 : Certified := ⟨(.node 4376233 1 (.node 4193283 18447940343585374213 (.node 3587711 70368744177665 (.node 3587707 131105 .empty .empty) (.node 4050901 536870915 .empty .empty)) (.node 4194271 9223372036854808585 (.node 4193921 67108865 .empty .empty) (.node 4210861 33 .empty .empty))) (.node 4505791 9223372036854808745 (.node 4484497 9007199254749185 (.node 4376243 17592187092993 .empty .empty) (.node 4486633 9225623836668461057 .empty .empty)) (.node 4663821 33573889 (.node 4521343 34359740417 .empty .empty) (.node 4700491 133249 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks35 : Certified := ⟨(.node 6028553 1152921504606846977 (.node 5453473 549755815937 (.node 4746493 9223380832947798145 (.node 4718583 9223372036855300121 .empty .empty) (.node 5411851 144115196674179105 .empty .empty)) (.node 5636053 1 (.node 5591041 34393827329 .empty .empty) (.node 5835007 9007199254740993 .empty .empty))) (.node 6087931 2097153 (.node 6065911 537034753 (.node 6040371 2305843009280804993 .empty .empty) (.node 6087713 268439553 .empty .empty)) (.node 6221857 35790849 (.node 6088701 2473901302915 .empty .empty) (.node 6241033 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks36 : Certified := join 4700541 577094088183254025 (by decide +kernel) masks34 masks35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks37 : Certified := join 3576343 524289 (by decide +kernel) masks33 masks36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks38 : Certified := ⟨(.node 6877111 9007199389483529 (.node 6291437 70368744440897 (.node 6290679 2164263427 (.node 6267367 36893488147419103265 .empty .empty) (.node 6290681 67108865 .empty .empty)) (.node 6428629 2251800484773921 (.node 6378067 1 .empty .empty) (.node 6428671 36893488147419103233 .empty .empty))) (.node 8117281 2199023386625 (.node 7840769 1 (.node 7119741 144115224591474753 .empty .empty) (.node 8101801 1 .empty .empty)) (.node 8181669 2305843019951120905 (.node 8181653 4379901953 .empty .empty) (.node 8387969 65537 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks39 : Certified := ⟨(.node 9043871 18014398509482049 (.node 8973309 549890097169 (.node 8454143 288234774198244357 (.node 8425093 8388745 .empty .empty) (.node 8751521 1 .empty .empty)) (.node 9039487 1 (.node 9009353 344065 .empty .empty) (.node 9039607 144115188075855873 .empty .empty))) (.node 9240227 70368760955137 (.node 9043967 4398046512129 (.node 9043899 549756867105 .empty .empty) (.node 9187561 579275648099418121 .empty .empty)) (.node 9258913 584250327169 (.node 9240559 8796093022345 .empty .empty) (.node 9401023 32897 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks40 : Certified := join 8388053 65617 (by decide +kernel) masks38 masks39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks41 : Certified := ⟨(.node 11964289 537002115 (.node 10310593 524289 (.node 9492991 8421377 (.node 9437171 288230376151712769 .empty .empty) (.node 9568183 8796093022209 .empty .empty)) (.node 11184127 570425347 (.node 10314669 2305845210417989921 .empty .empty) (.node 11270773 2057 .empty .empty))) (.node 12130831 134217729 (.node 12058531 8798240538625 (.node 12057083 1029 .empty .empty) (.node 12058601 1 .empty .empty)) (.node 12152703 23098980356920967425 (.node 12136237 137438953505 .empty .empty) (.node 12177343 9223512808702869505 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks42 : Certified := ⟨(.node 12756769 576460761430229025 (.node 12535807 144150372447945217 (.node 12484543 1 (.node 12436729 8421377 .empty .empty) (.node 12534271 137472647169 .empty .empty)) (.node 12581357 18014398510530561 (.node 12540421 9042383626870793 .empty .empty) (.node 12582813 4647714869267923329 .empty .empty))) (.node 14240183 4611686018427650049 (.node 13889783 274877911057 (.node 12855967 131073 .empty .empty) (.node 14239479 9223372036856872961 .empty .empty)) (.node 14305591 9223372586612727937 (.node 14304133 8423425 .empty .empty) (.node 14349463 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks43 : Certified := join 12177401 4611690416473899009 (by decide +kernel) masks41 masks42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks44 : Certified := join 9437157 562949953486851 (by decide +kernel) masks40 masks43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks45 : Certified := join 6241161 2251972787044875 (by decide +kernel) masks37 masks44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks46 : Certified := ⟨(.node 16646017 515 (.node 16077161 288230376151711809 (.node 15681541 576460752840296609 (.node 15680593 134217737 .empty .empty) (.node 16076041 9259400833873740417 .empty .empty)) (.node 16233571 2251834307641345 (.node 16200809 1 .empty .empty) (.node 16360419 9148006269976707 .empty .empty))) (.node 16844683 9223372036989026305 (.node 16777183 1 (.node 16773017 4456513 .empty .empty) (.node 16843573 1 .empty .empty)) (.node 16907767 2097153 (.node 16900087 1 .empty .empty) (.node 16908159 38281146588463233 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks47 : Certified := ⟨(.node 18084233 4503599627371525 (.node 17946497 65601 (.node 17937607 8705 (.node 17879441 4456449 .empty .empty) (.node 17945989 180422180905 .empty .empty)) (.node 18018683 68719481089 (.node 17946601 9150273205305345 .empty .empty) (.node 18020201 18018796555993157 .empty .empty))) (.node 18480431 4398046773249 (.node 18087913 1 (.node 18087743 18295873486192641 .empty .empty) (.node 18374131 9147936877346825 .empty .empty)) (.node 18803723 1125899973967889 (.node 18802101 146367005069428803 .empty .empty) (.node 18874111 2199023255585 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks48 : Certified := join 17505001 43989055078433 (by decide +kernel) masks46 masks47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks49 : Certified := ⟨(.node 22368253 8796093054977 (.node 20621113 1 (.node 18986881 549755813897 (.node 18874367 1029 .empty .empty) (.node 19134103 129 .empty .empty)) (.node 20631333 17180131345 (.node 20629321 557193 .empty .empty) (.node 22368223 32897 .empty .empty))) (.node 23928577 137438961667 (.node 22544341 1 (.node 22541503 576461336418975745 .empty .empty) (.node 23925911 4398046511105 .empty .empty)) (.node 24114281 4398046511105 (.node 23928823 524289 .empty .empty) (.node 24117179 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks50 : Certified := ⟨(.node 24887809 32777 (.node 24351727 9007199254741025 (.node 24264547 1 (.node 24260671 576460752311820289 .empty .empty) (.node 24349861 2233382993921 .empty .empty)) (.node 24882853 8796227764233 (.node 24351843 17180917769 .empty .empty) (.node 24885919 2251799813693955 .empty .empty))) (.node 25083391 2251799813685281 (.node 25072651 2097163 (.node 24966041 288230393331580929 .empty .empty) (.node 25079311 8396801 .empty .empty)) (.node 27290903 4415226384389 (.node 25161727 37383395344385 .empty .empty) (.node 27776739 576460752840298529 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks51 : Certified := join 24164417 262145 (by decide +kernel) masks49 masks50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks52 : Certified := join 18874343 1154047404530466817 (by decide +kernel) masks48 masks51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks53 : Certified := ⟨(.node 33548287 563087392374785 (.node 32726741 1073741889 (.node 28704549 45353207534354465 (.node 28703743 8390657 .empty .empty) (.node 31363039 34359746593 .empty .empty)) (.node 33292033 9223372036863164417 (.node 33288097 1 .empty .empty) (.node 33426781 11565243879597277193 .empty .empty))) (.node 33683863 140739635839105 (.node 33552381 1 (.node 33552341 4611686018494496769 .empty .empty) (.node 33554167 9007199254741025 .empty .empty)) (.node 33689941 140738025226753 (.node 33687103 8796093546633 .empty .empty) (.node 33809653 2057 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks54 : Certified := ⟨(.node 36175803 4362142721 (.node 35892867 306244796136032019 (.node 33816533 17179934721 (.node 33816511 140737488881697 .empty .empty) (.node 33816571 35184372088833 .empty .empty)) (.node 36157951 549755813889 (.node 36037481 1125899906842625 .empty .empty) (.node 36171249 2251868549976065 .empty .empty))) (.node 37602813 288230376152236041 (.node 36392493 16641 (.node 36175871 4629700691881885697 .empty .empty) (.node 37601303 275146359041 .empty .empty)) (.node 37607407 2305843009213702145 (.node 37604207 16449 .empty .empty) (.node 37607421 1125900446334985 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks55 : Certified := join 33810431 262209 (by decide +kernel) masks53 masks54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks56 : Certified := ⟨(.node 43622281 2251799822073857 (.node 38567861 1130298020462657 (.node 38272951 36028805778800801 (.node 38268133 140737488355329 .empty .empty) (.node 38273023 8912897 .empty .empty)) (.node 43289347 153122387330727937 (.node 41258359 144115196668412417 .empty .empty) (.node 43294681 8830461149737 .empty .empty))) (.node 45075073 2147483777 (.node 44728351 1 (.node 43630207 131073 .empty .empty) (.node 44731051 2233383124993 .empty .empty)) (.node 45083263 1 (.node 45083221 536870913 .empty .empty) (.node 45088639 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks57 : Certified := ⟨(.node 48695561 16385 (.node 48228539 1 (.node 47857153 576460752303423489 (.node 46680041 4194369 .empty .empty) (.node 48228331 2049 .empty .empty)) (.node 48521167 8589934593 (.node 48328097 1126999435247621 .empty .empty) (.node 48550081 8201 .empty .empty))) (.node 49938051 4194369 (.node 49747297 536879105 (.node 48709567 2097665 .empty .empty) (.node 49930303 1 .empty .empty)) (.node 50137111 2260596076619785 (.node 49938431 1 .empty .empty) (.node 50138623 36028797018963969 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks58 : Certified := join 46315249 1 (by decide +kernel) masks56 masks57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks59 : Certified := join 37618201 576460752311812609 (by decide +kernel) masks55 masks58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks60 : Certified := join 28598923 36028797018963969 (by decide +kernel) masks52 masks59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks61 : Certified := join 14351863 140737488355329 (by decide +kernel) masks45 masks60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks62 : Certified := join 2410491 17180419205 (by decide +kernel) masks30 masks61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks63 : Certified := ⟨(.node 51428863 140737488355329 (.node 51022123 36028797018966025 (.node 50331549 137489350659 (.node 50317313 1 .empty .empty) (.node 51018313 134219785 .empty .empty)) (.node 51414529 2314850758233292809 (.node 51027511 36030996075773955 .empty .empty) (.node 51419959 33281 .empty .empty))) (.node 56960643 36028865806073857 (.node 55016887 1 (.node 55015423 36028797018963969 .empty .empty) (.node 56747791 36029346808856577 .empty .empty)) (.node 57188503 8913025 (.node 56960951 65 .empty .empty) (.node 57194551 562949953421313 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks64 : Certified := ⟨(.node 66848101 549890031657 (.node 64946143 8796093054977 (.node 64815103 524289 (.node 57409463 17596481016069 .empty .empty) (.node 64930057 35 .empty .empty)) (.node 66576067 33 (.node 66572383 34359738369 .empty .empty) (.node 66584449 8388609 .empty .empty))) (.node 67622101 8195 (.node 67108351 144115188075888649 (.node 67104641 1 .empty .empty) (.node 67374421 8804682956801 .empty .empty)) (.node 67633023 1045 (.node 67631071 134217769 .empty .empty) (.node 71778241 144115188075888641 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks65 : Certified := join 57397783 9 (by decide +kernel) masks63 masks64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks66 : Certified := ⟨(.node 73924399 141289391652995 (.node 72351537 268435459 (.node 72343423 576460752303423489 (.node 72315391 137438961665 .empty .empty) (.node 72349183 8421377 .empty .empty)) (.node 73491217 2097153 (.node 72351583 576460752303423489 .empty .empty) (.node 73499497 33 .empty .empty))) (.node 75938761 2253998870495745 (.node 74069887 33 (.node 74061961 8796093022369 .empty .empty) (.node 75214751 1196268651020353 .empty .empty)) (.node 76536631 549755814401 (.node 76528513 524297 .empty .empty) (.node 76545829 537427977 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks67 : Certified := ⟨(.node 93359137 35184372088833 (.node 90144643 140737488355329 (.node 89456641 655491 (.node 87271423 2049 .empty .empty) (.node 89456671 2049 .empty .empty)) (.node 90166399 140874960863233 (.node 90166183 9 .empty .empty) (.node 92630371 2199023779875 .empty .empty))) (.node 97419103 129 (.node 96658049 4294967313 (.node 96468233 81921 .empty .empty) (.node 97045657 1 .empty .empty)) (.node 99502849 36204718913003553 (.node 99494467 1 .empty .empty) (.node 99856417 8589934593 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks68 : Certified := join 87271381 8323 (by decide +kernel) masks66 masks67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks69 : Certified := join 71785607 18295873486192657 (by decide +kernel) masks65 masks68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks70 : Certified := ⟨(.node 100650623 1152921504875544657 (.node 100278271 144115188109935105 (.node 100266031 2251799813685249 (.node 99876737 1 .empty .empty) (.node 100268101 8796093022337 .empty .empty)) (.node 100644861 36033197212958785 (.node 100335583 2049 .empty .empty) (.node 100646911 36028799166447745 .empty .empty))) (.node 102044119 139 (.node 100663097 1152925971372839169 (.node 100662501 2149875723 .empty .empty) (.node 102036553 2260595906707457 .empty .empty)) (.node 102858751 549755813897 (.node 102049621 1 .empty .empty) (.node 113909729 72058693549621249 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks71 : Certified := ⟨(.node 129620863 524289 (.node 114819069 6442590209 (.node 114806623 2049 (.node 114800311 134873091 .empty .empty) (.node 114818853 550158467145 .empty .empty)) (.node 128617429 8830452891681 (.node 128608201 34359740449 .empty .empty) (.node 128861311 576460752303556609 .empty .empty))) (.node 133152769 41945121 (.node 129852187 570425345 (.node 129629219 4097 .empty .empty) (.node 129891361 134356993 .empty .empty)) (.node 135265917 69055479889 (.node 133168771 2305843009213696001 .empty .empty) (.node 135266003 4295032897 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks72 : Certified := join 114367663 8421377 (by decide +kernel) masks70 masks71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks73 : Certified := ⟨(.node 148158463 1 (.node 146982307 131075 (.node 144702463 557057 (.node 144149441 288230376151711745 .empty .empty) (.node 144703051 36028797018966529 .empty .empty)) (.node 148157473 8796093022209 (.node 146982361 2336462217219 .empty .empty) (.node 148158391 36029346774779905 .empty .empty))) (.node 151895047 536870913 (.node 151868251 551903297537 (.node 150415869 144116287721701905 .empty .empty) (.node 151887871 524291 .empty .empty)) (.node 153064063 34953 (.node 153047683 1 .empty .empty) (.node 153073189 577023702298787873 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks74 : Certified := ⟨(.node 199728201 288230376151719939 (.node 194838429 37377 (.node 193315361 70368744177665 (.node 180353653 1 .empty .empty) (.node 194774317 144150373018370049 .empty .empty)) (.node 199005823 1 (.node 198989569 641 .empty .empty) (.node 199721089 140739635839009 .empty .empty))) (.node 200548351 36037593246728193 (.node 199753471 705922972786689 (.node 199753347 72057594038059013 .empty .empty) (.node 200519821 576460891889895425 .empty .empty)) (.node 200669701 36028797027352577 (.node 200555743 576460752303423497 .empty .empty) (.node 201325001 1130572831260677 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks75 : Certified := join 174542761 8796093022241 (by decide +kernel) masks73 masks74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks76 : Certified := join 140040123 17179885825 (by decide +kernel) masks72 masks75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks77 : Certified := join 99864291 18093563348779081 (by decide +kernel) masks69 masks76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks78 : Certified := ⟨(.node 229636607 67125569 (.node 212954999 17 (.node 204073033 1 (.node 201326143 34359738369 .empty .empty) (.node 205695487 1 .empty .empty)) (.node 229566853 524289 (.node 228890551 3 .empty .empty) (.node 229585539 36028797018964003 .empty .empty))) (.node 259752001 32769 (.node 229637851 36028797018963971 (.node 229637487 4415226445825 .empty .empty) (.node 257755009 33554433 .empty .empty)) (.node 266305411 576460752304078851 (.node 261814143 1407396362601473 .empty .empty) (.node 269496781 2177 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks79 : Certified := ⟨(.node 303775741 149535728994441 (.node 289404699 563534354190339 (.node 288323561 1 (.node 287144489 1 .empty .empty) (.node 288367627 8589934593 .empty .empty)) (.node 300859007 360287970190754817 (.node 300834813 34359739401 .empty .empty) (.node 303720121 1 .empty .empty))) (.node 346357321 8804685053955 (.node 306151423 34359738369 (.node 303792127 1 .empty .empty) (.node 306181783 1 .empty .empty)) (.node 349084543 1 (.node 349043083 32769 .empty .empty) (.node 357826687 131073 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks80 : Certified := join 280077411 563508299309089 (by decide +kernel) masks78 masks79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks81 : Certified := ⟨(.node 399506313 4793887876973593 (.node 389674083 1125899906842881 (.node 388185601 524291 (.node 385875209 1 .empty .empty) (.node 388351657 562949953560609 .empty .empty)) (.node 398133259 2199023780353 (.node 398011903 549755813889 .empty .empty) (.node 398206849 35321945292803 .empty .empty))) (.node 402497551 9007201402226721 (.node 401023261 2147483649 (.node 399506567 1130297953616897 .empty .empty) (.node 401208331 2251937789642785 .empty .empty)) (.node 402650111 1073742849 (.node 402603647 4672925732865 .empty .empty) (.node 402651967 2097665 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks82 : Certified := ⟨(.node 518421121 9007199254872067 (.node 457628683 1 (.node 411410431 10997263761451 (.node 408145993 36178364960079881 .empty .empty) (.node 436654321 45035996282128385 .empty .empty)) (.node 514464427 2199023255553 (.node 459275701 2097193 .empty .empty) (.node 515445247 8193 .empty .empty))) (.node 532672417 1 (.node 519568417 536870913 (.node 519503011 2654337 .empty .empty) (.node 532610821 139297 .empty .empty)) (.node 536866807 562949953552385 (.node 536835349 562984313159681 .empty .empty) (.node 539039701 8589936673 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks83 : Certified := join 408141001 2251937386856579 (by decide +kernel) masks81 masks82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks84 : Certified := join 382858391 17179885633 (by decide +kernel) masks80 masks83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks85 : Certified := ⟨(.node 612228103 134217729 (.node 578813951 262145 (.node 576641047 2199023255553 (.node 541060959 1099511627801 .empty .empty) (.node 578807743 8388609 .empty .empty)) (.node 607551487 37383395344385 (.node 607551103 140739635839105 .empty .empty) (.node 607576063 140737622573065 .empty .empty))) (.node 698169343 1 (.node 692591071 32769 (.node 612366631 1 .empty .empty) (.node 692715937 1 .empty .empty)) (.node 721283713 549755816065 (.node 715778731 9007199256838147 .empty .empty) (.node 721418869 33281 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks86 : Certified := ⟨(.node 779194561 144123984170975243 (.node 771745841 1125899911036933 (.node 771610601 67371009 (.node 746778889 144115188078086153 .empty .empty) (.node 771649537 131073 .empty .empty)) (.node 776370211 537002017 (.node 773265027 144115188075855873 .empty .empty) (.node 776435617 35184372219907 .empty .empty))) (.node 795955609 2147483649 (.node 779353121 17179869185 (.node 779353087 35184374185985 .empty .empty) (.node 779353727 288230377225719809 .empty .empty)) (.node 799014911 4195329 (.node 799012499 1 .empty .empty) (.node 802120057 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks87 : Certified := join 741045889 175964979988617 (by decide +kernel) masks85 masks86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks88 : Certified := ⟨(.node 805300007 1025 (.node 802683397 2199023263745 (.node 802285591 36028797019496961 (.node 802224127 1 .empty .empty) (.node 802668511 33 .empty .empty)) (.node 805203967 131073 (.node 805169153 70643622084613 .empty .empty) (.node 805300003 34359771137 .empty .empty))) (.node 880176001 36031004632154115 (.node 805304831 262209 (.node 805300211 1 .empty .empty) (.node 822715009 34359738369 .empty .empty)) (.node 880279529 65537 (.node 880185343 9 .empty .empty) (.node 914931961 8796093030435 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks89 : Certified := ⟨(.node 1039010977 536870913 (.node 1030889983 34359738369 (.node 915113911 2129953 (.node 915107863 8388737 .empty .empty) (.node 918454269 4503599627501601 .empty .empty)) (.node 1036842241 1 (.node 1030894687 1 .empty .empty) (.node 1038999817 1 .empty .empty))) (.node 1082128351 161 (.node 1073602561 36028806147866627 (.node 1039135843 1 .empty .empty) (.node 1073733343 32769 .empty .empty)) (.node 1153188329 4097 (.node 1153187887 1 .empty .empty) (.node 1175881951 129 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks90 : Certified := join 915001783 549755815945 (by decide +kernel) masks88 masks89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks91 : Certified := join 802193407 1 (by decide +kernel) masks87 masks90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks92 : Certified := join 541048567 8589934593 (by decide +kernel) masks84 masks91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks93 : Certified := join 201325053 72057615521157125 (by decide +kernel) masks77 masks92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks94 : Certified := ⟨(.node 1431308287 2207613190145 (.node 1224579073 9 (.node 1215159241 134218241 (.node 1185140863 2049 .empty .empty) (.node 1224512503 1 .empty .empty)) (.node 1224734359 1 (.node 1224596353 1 .empty .empty) (.node 1224734431 1 .empty .empty))) (.node 1442829181 8623489025 (.node 1442576341 562949953423881 (.node 1442396833 9 .empty .empty) (.node 1442576383 524289 .empty .empty)) (.node 1493762047 3 (.node 1493761289 1 .empty .empty) (.node 1531428991 565183336417283 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks95 : Certified := ⟨(.node 1558705663 2251799813685249 (.node 1546522561 2149580833 (.node 1543221247 3 (.node 1543204867 137439084545 .empty .empty) (.node 1543492073 65 .empty .empty)) (.node 1558453537 1 (.node 1552745377 33 .empty .empty) (.node 1558705251 549760010249 .empty .empty))) (.node 1604381431 8798240505985 (.node 1592047489 144115188077953537 (.node 1591852417 1 .empty .empty) (.node 1598017251 144115188109467785 .empty .empty)) (.node 1604445943 2251799814209537 (.node 1604440111 140739635838979 .empty .empty) (.node 1604452351 703689589391361 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks96 : Certified := join 1531442327 4194321 (by decide +kernel) masks94 masks95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks97 : Certified := ⟨(.node 2077753897 1 (.node 1610600063 18014398509481985 (.node 1610407423 129 (.node 1610283007 1 .empty .empty) (.node 1610416127 4398046576645 .empty .empty)) (.node 1645739989 42949675137 (.node 1610600421 8657043585 .empty .empty) (.node 1760352001 8589935105 .empty .empty))) (.node 2147074051 2199056809987 (.node 2130434143 134217729 (.node 2078020963 1 .empty .empty) (.node 2130702241 2149580801 .empty .empty)) (.node 2147477503 32769 (.node 2147205121 536871041 .empty .empty) (.node 2147483647 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks98 : Certified := ⟨(.node 2449008643 8388609 (.node 2370535423 2049 (.node 2314760197 1 (.node 2164194271 36591746972385283 .empty .empty) (.node 2315231231 17179869189 .empty .empty)) (.node 2430205951 11274289155 (.node 2430205927 1 .empty .empty) (.node 2448903073 1 .empty .empty))) (.node 2863131307 2199023255553 (.node 2449454191 532483 (.node 2449024951 3 .empty .empty) (.node 2792684149 2181038081 .empty .empty)) (.node 2884788163 524289 (.node 2863132543 129 .empty .empty) (.node 2885151361 562952100904961 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks99 : Certified := join 2155960789 2748779069569 (by decide +kernel) masks97 masks98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks100 : Certified := join 1604842507 562949953421313 (by decide +kernel) masks96 masks99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks101 : Certified := ⟨(.node 3195539329 36030998860791809 (.node 3062857981 1 (.node 2987522623 1 (.node 2885659093 524289 .empty .empty) (.node 2987524093 36169534507319297 .empty .empty)) (.node 3086983363 134217857 (.node 3062881733 1099511627777 .empty .empty) (.node 3117407529 549790421121 .empty .empty))) (.node 3209681953 9 (.node 3209160727 1 (.node 3208756741 9007199254749185 .empty .empty) (.node 3209166847 35 .empty .empty)) (.node 3221200029 537397265 (.node 3210739711 536870953 .empty .empty) (.node 3221200127 17592454483969 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks102 : Certified := ⟨(.node 4261412863 1 (.node 4156522561 2251799847239689 (.node 4014442891 2199023255561 (.node 3659755873 1 .empty .empty) (.node 4156023049 137472507907 .empty .empty)) (.node 4260888607 1 (.node 4260632449 36028799703318529 .empty .empty) (.node 4261379209 562960825059331 .empty .empty))) (.node 4741068439 2251799847272457 (.node 4311528961 9185459725443073 (.node 4294434817 1 .empty .empty) (.node 4327729793 4097 .empty .empty)) (.node 4813744151 17409 (.node 4813357053 17592186110993 .empty .empty) (.node 4860608503 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks103 : Certified := join 3221219327 90076391734771781 (by decide +kernel) masks101 masks102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks104 : Certified := ⟨(.node 6210701449 140875464706049 (.node 5726257153 1 (.node 4898413441 35184374317057 (.node 4897796803 9 .empty .empty) (.node 4898909623 1 .empty .empty)) (.node 5770297219 137438953473 (.node 5769603841 2049 .empty .empty) (.node 5974231111 2147483659 .empty .empty))) (.node 6417542017 536871427 (.node 6367605121 2081 (.node 6234038537 268439825 .empty .empty) (.node 6392106723 68987912257 .empty .empty)) (.node 6417797167 1 (.node 6417544087 545 .empty .empty) (.node 6417809407 8589934593 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks105 : Certified := ⟨(.node 6442432511 5 (.node 6441383939 1 (.node 6418333693 129 (.node 6418333183 1 .empty .empty) (.node 6421428901 34362368003 .empty .empty)) (.node 6442431487 3 (.node 6441656321 1 .empty .empty) (.node 6442432509 563087660810753 .empty .empty))) (.node 7347624833 68719476753 (.node 7041482729 17592187092993 (.node 6442450941 131617 .empty .empty) (.node 7319502403 1 .empty .empty)) (.node 8311039369 35227321794561 (.node 8248160161 8589936641 .empty .empty) (.node 8312038171 34359738377 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks106 : Certified := join 6418315333 36028797153181697 (by decide +kernel) masks104 masks105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks107 : Certified := join 4860673921 184863982356993 (by decide +kernel) masks103 masks106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks108 : Certified := join 2885156863 8796093022337 (by decide +kernel) masks100 masks107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks109 : Certified := ⟨(.node 9795640321 2251799815815169 (.node 8588877823 1 (.node 8588345347 1 (.node 8522760577 1 .empty .empty) (.node 8588861443 1 .empty .empty)) (.node 9260924927 17179869201 (.node 8655470589 2336462274689 .empty .empty) (.node 9720307711 1 .empty .empty))) (.node 11856610399 1 (.node 11168707201 137439477793 (.node 9796817539 2097185 .empty .empty) (.node 11539202179 8388609 .empty .empty)) (.node 12347936561 1 (.node 12347805697 33554433 .empty .empty) (.node 12422979607 3 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks110 : Certified := ⟨(.node 12882255877 131073 (.node 12834300547 9007199288426497 (.node 12784238589 257 (.node 12735340417 8589934593 .empty .empty) (.node 12834039727 1 .empty .empty)) (.node 12835582093 2147483649 (.node 12835070047 1 .empty .empty) (.node 12838663531 139265 .empty .empty))) (.node 16461849601 3 (.node 13164511189 2097153 (.node 12882526211 18014398509481985 .empty .empty) (.node 14084229121 35734262120449 .empty .empty)) (.node 16622070811 1 (.node 16496328703 8796101410817 .empty .empty) (.node 16624123903 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks111 : Certified := join 12422984737 2097153 (by decide +kernel) masks109 masks110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks112 : Certified := ⟨(.node 24695866889 4503599627370497 (.node 19591271299 129 (.node 17176674313 2049 (.node 16626188353 34368127113 .empty .empty) (.node 18962244481 137 .empty .empty)) (.node 23081073313 141287244169217 (.node 19595507713 1 .empty .empty) (.node 23085272701 1 .empty .empty))) (.node 25685867173 524289 (.node 25470579361 137472507905 (.node 24843929647 9007207844806691 .empty .empty) (.node 25673132791 8590101001 .empty .empty)) (.node 33246337027 1 (.node 25769730047 1125899907891205 .empty .empty) (.node 33246352417 137438953505 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks113 : Certified := ⟨(.node 46170533749 2251799813685249 (.node 37928565793 8796093024257 (.node 34355150881 2097153 (.node 33252179497 1 .empty .empty) (.node 34355273761 1 .empty .empty)) (.node 39187073953 32905 (.node 38881230721 33 .empty .empty) (.node 39191276911 131073 .empty .empty))) (.node 49392123881 17184063489 (.node 49391505409 2049 (.node 49385287747 513 .empty .empty) (.node 49391982569 17661175005185 .empty .empty)) (.node 51539607551 1 (.node 49687375393 140737622607873 .empty .empty) (.node 66504375841 2199023386625 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks114 : Certified := join 33247986217 8193 (by decide +kernel) masks112 masks113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks115 : Certified := join 16624183297 131073 (by decide +kernel) masks111 masks114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks116 : Certified := ⟨(.node 78382479361 136314881 (.node 68718952447 1 (.node 68710170691 8193 (.node 68706353251 34359738369 .empty .empty) (.node 68718821377 513 .empty .empty)) (.node 73809959809 598134996600833 (.node 68991451093 1 .empty .empty) (.node 74087305217 17196650513 .empty .empty))) (.node 92341796821 140737488355457 (.node 92324838049 549755813897 (.node 78382534039 2287533941588097 .empty .empty) (.node 92341532629 129 .empty .empty)) (.node 98012495849 1 (.node 92341796863 1 .empty .empty) (.node 98771046529 2147491841 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks117 : Certified := ⟨(.node 137422045183 9 (.node 136364134561 131585 (.node 103078297601 70368744177729 (.node 102693339103 2049 .empty .empty) (.node 132992729641 1 .empty .empty)) (.node 137421389857 3 (.node 137420996737 1 .empty .empty) (.node 137421905953 8388609 .empty .empty))) (.node 156764809219 140737490452481 (.node 137437872127 562949953429505 (.node 137437511683 9 .empty .empty) (.node 156749220769 34402213889 .empty .empty)) (.node 156766306231 549755813891 (.node 156765857719 137438986241 .empty .empty) (.node 183240753109 1 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks118 : Certified := join 98782916611 1 (by decide +kernel) masks116 masks117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks119 : Certified := ⟨(.node 272730423169 33554433 (.node 265983881809 8796126576649 (.node 206158430111 1 (.node 191199418369 3 .empty .empty) (.node 265937271049 137439477761 .empty .empty)) (.node 266017376257 536870913 (.node 265985982463 9 .empty .empty) (.node 272729642881 549756338305 .empty .empty))) (.node 274842517603 34360262657 (.node 274842181897 8225 (.node 274827034723 1 .empty .empty) (.node 274842255427 33563137 .empty .empty)) (.node 303396060193 129 (.node 274842779647 1 .empty .empty) (.node 313496582281 2155880449 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks120 : Certified := ⟨(.node 549684503041 35651713 (.node 531973857313 32769 (.node 412232163493 140771848093697 (.node 395129688097 545 .empty .empty) (.node 412315549697 70368744177665 .empty .empty)) (.node 549650809627 1 (.node 532035005737 1 .empty .empty) (.node 549683986633 1 .empty .empty))) (.node 1580528078881 175921863067649 (.node 824633720831 1 (.node 549687132289 2199065198595 .empty .empty) (.node 1064075593729 34359869441 .empty .empty)) (.node 2128156294177 37383395344417 (.node 2128150205473 134250497 .empty .empty) (.node 20063939713921 8589934601 .empty .empty)))), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks121 : Certified := join 369300078463 8830452760577 (by decide +kernel) masks119 masks120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks122 : Certified := join 184648581001 2281736195 (by decide +kernel) masks118 masks121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks123 : Certified := join 68182084489 33554433 (by decide +kernel) masks115 masks122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks124 : Certified := join 8522758417 35184908959745 (by decide +kernel) masks108 masks123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks125 : Certified := join 1185110281 144115196665790475 (by decide +kernel) masks93 masks124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def masks126 : Certified := join 50142241 563087425961985 (by decide +kernel) masks62 masks125

private def keepSeed (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (screen masks126.val (Nat.succ n)) true false) r

private theorem keepSeed_eq (r : Nat) : keepSeed r = FastSharp.keepLit r := by
  cases r with
  | zero => rfl
  | succ n =>
    change sel (screen masks126.val (Nat.succ n)) true false = FastSharp.keepLit (Nat.succ n)
    rw [screen_eq _ masks126.property]
    cases FastSharp.keepLit (Nat.succ n) <;> rfl

private def scanF (accept : Nat → Bool) (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => FastSharp.maxF acc (FastSharp.cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      FastSharp.sel (Nat.ble (FastSharp.cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (FastSharp.sel (accept (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (FastSharp.maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

private def pathMassF (accept : Nat → Bool) (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => FastSharp.cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => FastSharp.cdivF (Nat.add P (Nat.mul r (scanF accept P L r ih L 0))) (Nat.add r 1))
    d

private def pmLit (accept : Nat → Bool) (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF accept P 4 3 0)
    (fun k _ => Nat.add (pathMassF accept P 4 3 (Nat.succ k)) 0) r

private def emitW (accept : Nat → Bool) (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) w) acc
        (FastSharp.sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (FastSharp.sel (accept (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

private def emitV (accept : Nat → Bool) (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW accept D N g e (Nat.add N 2) (FastSharp.jump D (Nat.mul 2 m)) acc)))
    f

private def subsets (accept : Nat → Bool) (D N b : Nat) (ts : List Nat) : Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV accept D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (accept : Nat → Bool) (ts : List Nat) (D N b : Nat) : List TernaryCheck.Cand :=
  subsets accept D N b ts 1 [] (emitV accept D N [] b 0 1 [])

private def node (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (FastSharp.sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (successors accept tops D (FastSharp.minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (FastSharp.lenL tops))))

private def run (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node accept k pm leaf fr ih) f

private def evaluate (accept : Nat → Bool) (s v bits : Nat)
    (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run accept (FastSharp.kOf s v bits) (pmLit accept (Nat.pow 2 (Nat.add bits 40)))
    (FastSharp.leafF tabs) fr 96 num den tops H sp

def runOf := evaluate keepSeed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem runOf_eq (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) :
    runOf s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  unfold runOf
  rw [show keepSeed = FastSharp.keepLit from funext keepSeed_eq]
  rfl

end
end Prefix991.SeedMasks

#print axioms Prefix991.SeedMasks.runOf_eq
