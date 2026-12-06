import SparseAllWindows
import FixedAbsoluteAnchors
import Trajectory

/-! The four registered bounds follow from 125 exact ranks and certified survivor differences. -/
namespace W854.SparseTrajectory
open H2SegT W854.SparseAllWindows W854.SparseWindows W854.SparseRanks W854.FixedAnchors W854.Forward

set_option maxRecDepth 250000
set_option maxHeartbeats 0

private theorem later {x q r : ℕ} (h : Nat.primeCounting x = r) (order : x + 1 ≤ q) :
    r ≤ Nat.primeCounting' q := by
  change Nat.primeCounting' (x + 1) = r at h
  exact h.ge.trans (Nat.monotone_primeCounting' order)

private theorem early {x c : ℕ} (started : 8192 ≤ x+1) (small : x < 8192^2)
    (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c) :
    c + 1028 - 1 ≤ Nat.primeCounting' (x+1) :=
  (bootstrap started small h).ge

private theorem w1 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 94085017)
    (h : Fc 8192 (q/2) = Fc 8192 34100040 + l) :
    5439807 - (1450757 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 94085017) (start := Fc 8192 34100040)
    (left := l) (right := 1450757) (by decide) hq leq rank94085016.ge h (c88 (359604,1450757) (by decide))

private theorem w2 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 94085732)
    (h : Fc 8192 (q/2) = Fc 8192 47042525 + l) :
    5439846 - (38 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 94085732) (start := Fc 8192 47042525)
    (left := l) (right := 38) (by decide) hq leq rank94085731.ge h (c89 (341,38) (by decide))

private theorem w3 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 102819661)
    (h : Fc 8192 (q/2) = Fc 8192 47273115 + l) :
    5914512 - (468115 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 102819661) (start := Fc 8192 47273115)
    (left := l) (right := 468115) (by decide) hq leq rank102819660.ge h (c97 (466713,468115) (by decide))

private theorem w4 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 109391713)
    (h : Fc 8192 (q/2) = Fc 8192 52041126 + l) :
    6270330 - (301791 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 109391713) (start := Fc 8192 52041126)
    (left := l) (right := 301791) (by decide) hq leq rank109391712.ge h (c103 (33300,301791) (by decide))

private theorem w5 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 115796437)
    (h : Fc 8192 (q/2) = Fc 8192 56928198 + l) :
    6615540 - (110418 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 115796437) (start := Fc 8192 56928198)
    (left := l) (right := 110418) (by decide) hq leq rank115796436.ge h (c105 (445734,110418) (by decide))

private theorem w6 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 118537035)
    (h : Fc 8192 (q/2) = Fc 8192 58827451 + l) :
    6763130 - (50330 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 118537035) (start := Fc 8192 58827451)
    (left := l) (right := 50330) (by decide) hq leq rank118537034.ge h (c106 (441066,50330) (by decide))

private theorem w7 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 122010217)
    (h : Fc 8192 (q/2) = Fc 8192 60011346 + l) :
    6949592 - (113420 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 122010217) (start := Fc 8192 60011346)
    (left := l) (right := 113420) (by decide) hq leq rank122010216.ge h (c108 (469476,113420) (by decide))

private theorem w8 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 128023153)
    (h : Fc 8192 (q/2) = Fc 8192 62990796 + l) :
    7272283 - (116943 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 128023153) (start := Fc 8192 62990796)
    (left := l) (right := 116943) (by decide) hq leq rank128023152.ge h (c110 (496494,116943) (by decide))

private theorem w9 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 132752132)
    (h : Fc 8192 (q/2) = Fc 8192 65863308 + l) :
    7525340 - (58664 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 132752132) (start := Fc 8192 65863308)
    (left := l) (right := 58664) (by decide) hq leq rank132752131.ge h (c111 (512758,58664) (by decide))

private theorem w10 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 139423849)
    (h : Fc 8192 (q/2) = Fc 8192 68665332 + l) :
    7881420 - (120193 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 139423849) (start := Fc 8192 68665332)
    (left := l) (right := 120193) (by decide) hq leq rank139423848.ge h (c113 (522306,120193) (by decide))

private theorem w11 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 144796057)
    (h : Fc 8192 (q/2) = Fc 8192 71316291 + l) :
    8167803 - (124688 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 144796057) (start := Fc 8192 71316291)
    (left := l) (right := 124688) (by decide) hq leq rank144796056.ge h (c116 (33165,124688) (by decide))

private theorem w12 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 149950951)
    (h : Fc 8192 (q/2) = Fc 8192 73096926 + l) :
    8441844 - (216445 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 149950951) (start := Fc 8192 73096926)
    (left := l) (right := 216445) (by decide) hq leq rank149950950.ge h (c120 (305691,216445) (by decide))

private theorem w13 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 154883689)
    (h : Fc 8192 (q/2) = Fc 8192 76277793 + l) :
    8703394 - (134400 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 154883689) (start := Fc 8192 76277793)
    (left := l) (right := 134400) (by decide) hq leq rank154883688.ge h (c123 (115479,134400) (by decide))

private theorem w14 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 159591589)
    (h : Fc 8192 (q/2) = Fc 8192 78586194 + l) :
    8952789 - (139525 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 159591589) (start := Fc 8192 78586194)
    (left := l) (right := 139525) (by decide) hq leq rank159591588.ge h (c126 (161028,139525) (by decide))

private theorem w15 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 168357859)
    (h : Fc 8192 (q/2) = Fc 8192 80267621 + l) :
    9416324 - (452359 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 168357859) (start := Fc 8192 80267621)
    (left := l) (right := 452359) (by decide) hq leq rank168357858.ge h (c134 (241306,452359) (by decide))

private theorem w16 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 172424329)
    (h : Fc 8192 (q/2) = Fc 8192 84648837 + l) :
    9631078 - (181215 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 172424329) (start := Fc 8192 84648837)
    (left := l) (right := 181215) (by decide) hq leq rank172424328.ge h (c137 (514755,181215) (by decide))

private theorem w17 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 176289901)
    (h : Fc 8192 (q/2) = Fc 8192 86514015 + l) :
    9834818 - (189120 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 176289901) (start := Fc 8192 86514015)
    (left := l) (right := 189120) (by decide) hq leq rank176289900.ge h (c141 (58077,189120) (by decide))

private theorem w18 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 189831445)
    (h : Fc 8192 (q/2) = Fc 8192 94608394 + l) :
    10546566 - (35670 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 189831445) (start := Fc 8192 94608394)
    (left := l) (right := 35670) (by decide) hq leq rank189831444.ge h (c142 (307328,35670) (by decide))

private theorem w19 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 195537823)
    (h : Fc 8192 (q/2) = Fc 8192 96384342 + l) :
    10845641 - (161304 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 195537823) (start := Fc 8192 96384342)
    (left := l) (right := 161304) (by decide) hq leq rank195537822.ge h (c145 (335997,161304) (by decide))

private theorem w20 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 198152035)
    (h : Fc 8192 (q/2) = Fc 8192 98925015 + l) :
    10982164 - (17517 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 198152035) (start := Fc 8192 98925015)
    (left := l) (right := 17517) (by decide) hq leq rank198152034.ge h (c146 (151002,17517) (by decide))

private theorem w21 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 221015416)
    (h : Fc 8192 (q/2) = Fc 8192 100304724 + l) :
    12175327 - (1190982 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 221015416) (start := Fc 8192 100304724)
    (left := l) (right := 1190982) (by decide) hq leq rank221015415.ge h (c166 (241550,1190982) (by decide))

private theorem w22 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 230605567)
    (h : Fc 8192 (q/2) = Fc 8192 111043191 + l) :
    12674045 - (498625 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 230605567) (start := Fc 8192 111043191)
    (left := l) (right := 498625) (by decide) hq leq rank230605566.ge h (c175 (65304,498625) (by decide))

private theorem w23 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 233251279)
    (h : Fc 8192 (q/2) = Fc 8192 115531653 + l) :
    12811351 - (128084 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 233251279) (start := Fc 8192 115531653)
    (left := l) (right := 128084) (by decide) hq leq rank233251278.ge h (c178 (45414,128084) (by decide))

private theorem w24 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 234868543)
    (h : Fc 8192 (q/2) = Fc 8192 116739876 + l) :
    12895230 - (81420 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 234868543) (start := Fc 8192 116739876)
    (left := l) (right := 81420) (by decide) hq leq rank234868542.ge h (c180 (170109,81420) (by decide))

private theorem w25 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 236360599)
    (h : Fc 8192 (q/2) = Fc 8192 117522318 + l) :
    12972685 - (77178 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 236360599) (start := Fc 8192 117522318)
    (left := l) (right := 77178) (by decide) hq leq rank236360598.ge h (c182 (133695,77178) (by decide))

private theorem w26 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 236806009)
    (h : Fc 8192 (q/2) = Fc 8192 118219413 + l) :
    12995744 - (21536 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 236806009) (start := Fc 8192 118219413)
    (left := l) (right := 21536) (by decide) hq leq rank236806008.ge h (c183 (183591,21536) (by decide))

private theorem w27 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237087763)
    (h : Fc 8192 (q/2) = Fc 8192 118419420 + l) :
    13010442 - (14647 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237087763) (start := Fc 8192 118419420)
    (left := l) (right := 14647) (by decide) hq leq rank237087762.ge h (c184 (124461,14647) (by decide))

private theorem w28 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237266593)
    (h : Fc 8192 (q/2) = Fc 8192 118555788 + l) :
    13019751 - (9136 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237266593) (start := Fc 8192 118555788)
    (left := l) (right := 9136) (by decide) hq leq rank237266592.ge h (c185 (77508,9136) (by decide))

private theorem w29 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237377905)
    (h : Fc 8192 (q/2) = Fc 8192 118642395 + l) :
    13025497 - (5418 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237377905) (start := Fc 8192 118642395)
    (left := l) (right := 5418) (by decide) hq leq rank237377904.ge h (c186 (46557,5418) (by decide))

private theorem w30 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237446773)
    (h : Fc 8192 (q/2) = Fc 8192 118693254 + l) :
    13029086 - (3535 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237446773) (start := Fc 8192 118693254)
    (left := l) (right := 3535) (by decide) hq leq rank237446772.ge h (c187 (30132,3535) (by decide))

private theorem w31 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237487381)
    (h : Fc 8192 (q/2) = Fc 8192 118727022 + l) :
    13031174 - (1955 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237487381) (start := Fc 8192 118727022)
    (left := l) (right := 1955) (by decide) hq leq rank237487380.ge h (c188 (16668,1955) (by decide))

private theorem w32 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237512509)
    (h : Fc 8192 (q/2) = Fc 8192 118745814 + l) :
    13032484 - (1214 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237512509) (start := Fc 8192 118745814)
    (left := l) (right := 1214) (by decide) hq leq rank237512508.ge h (c189 (10440,1214) (by decide))

private theorem w33 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237529699)
    (h : Fc 8192 (q/2) = Fc 8192 118757604 + l) :
    13033393 - (866 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237529699) (start := Fc 8192 118757604)
    (left := l) (right := 866) (by decide) hq leq rank237529698.ge h (c190 (7245,866) (by decide))

private theorem w34 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237541813)
    (h : Fc 8192 (q/2) = Fc 8192 118765785 + l) :
    13034050 - (615 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237541813) (start := Fc 8192 118765785)
    (left := l) (right := 615) (by decide) hq leq rank237541812.ge h (c191 (5121,615) (by decide))

private theorem w35 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237551173)
    (h : Fc 8192 (q/2) = Fc 8192 118771698 + l) :
    13034543 - (455 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237551173) (start := Fc 8192 118771698)
    (left := l) (right := 455) (by decide) hq leq rank237551172.ge h (c192 (3888,455) (by decide))

private theorem w36 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237557365)
    (h : Fc 8192 (q/2) = Fc 8192 118776135 + l) :
    13034851 - (292 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237557365) (start := Fc 8192 118776135)
    (left := l) (right := 292) (by decide) hq leq rank237557364.ge h (c193 (2547,292) (by decide))

private theorem w37 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237559939)
    (h : Fc 8192 (q/2) = Fc 8192 118778907 + l) :
    13034975 - (115 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237559939) (start := Fc 8192 118778907)
    (left := l) (right := 115) (by decide) hq leq rank237559938.ge h (c194 (1062,115) (by decide))

private theorem w38 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237560443)
    (h : Fc 8192 (q/2) = Fc 8192 118780023 + l) :
    13035000 - (24 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560443) (start := Fc 8192 118780023)
    (left := l) (right := 24) (by decide) hq leq rank237560442.ge h (c195 (198,24) (by decide))

private theorem w39 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237560569)
    (h : Fc 8192 (q/2) = Fc 8192 118780248 + l) :
    13035006 - (5 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560569) (start := Fc 8192 118780248)
    (left := l) (right := 5) (by decide) hq leq rank237560568.ge h (c196 (36,5) (by decide))

private theorem w40 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237560857)
    (h : Fc 8192 (q/2) = Fc 8192 118780302 + l) :
    13035023 - (16 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560857) (start := Fc 8192 118780302)
    (left := l) (right := 16) (by decide) hq leq rank237560856.ge h (c197 (126,16) (by decide))

private theorem w41 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237561235)
    (h : Fc 8192 (q/2) = Fc 8192 118780455 + l) :
    13035050 - (23 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237561235) (start := Fc 8192 118780455)
    (left := l) (right := 23) (by decide) hq leq rank237561234.ge h (c198 (162,23) (by decide))

private theorem w42 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237562981)
    (h : Fc 8192 (q/2) = Fc 8192 118780698 + l) :
    13035152 - (98 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237562981) (start := Fc 8192 118780698)
    (left := l) (right := 98) (by decide) hq leq rank237562980.ge h (c199 (792,98) (by decide))

private theorem w43 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237564457)
    (h : Fc 8192 (q/2) = Fc 8192 118781580 + l) :
    13035235 - (78 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237564457) (start := Fc 8192 118781580)
    (left := l) (right := 78) (by decide) hq leq rank237564456.ge h (c200 (648,78) (by decide))

private theorem w44 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237566473)
    (h : Fc 8192 (q/2) = Fc 8192 118782363 + l) :
    13035363 - (121 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237566473) (start := Fc 8192 118782363)
    (left := l) (right := 121) (by decide) hq leq rank237566472.ge h (c201 (873,121) (by decide))

private theorem w45 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237568723)
    (h : Fc 8192 (q/2) = Fc 8192 118783515 + l) :
    13035473 - (93 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237568723) (start := Fc 8192 118783515)
    (left := l) (right := 93) (by decide) hq leq rank237568722.ge h (c202 (846,93) (by decide))

private theorem w46 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237570325)
    (h : Fc 8192 (q/2) = Fc 8192 118784505 + l) :
    13035566 - (92 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237570325) (start := Fc 8192 118784505)
    (left := l) (right := 92) (by decide) hq leq rank237570324.ge h (c203 (657,92) (by decide))

private theorem w47 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 237571549)
    (h : Fc 8192 (q/2) = Fc 8192 118785342 + l) :
    13035616 - (39 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237571549) (start := Fc 8192 118785342)
    (left := l) (right := 39) (by decide) hq leq rank237571548.ge h (c204 (432,39) (by decide))

private theorem w48 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 249968471)
    (h : Fc 8192 (q/2) = Fc 8192 122529758 + l) :
    13677714 - (288047 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 249968471) (start := Fc 8192 122529758)
    (left := l) (right := 288047) (by decide) hq leq rank249968470.ge h (c209 (357333,288047) (by decide))

private theorem w49 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 264129228)
    (h : Fc 8192 (q/2) = Fc 8192 129328167 + l) :
    14408830 - (321565 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 264129228) (start := Fc 8192 129328167)
    (left := l) (right := 321565) (by decide) hq leq rank264129227.ge h (c215 (115017,321565) (by decide))

private theorem w50 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 278020432)
    (h : Fc 8192 (q/2) = Fc 8192 135955348 + l) :
    15124318 - (360082 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 278020432) (start := Fc 8192 135955348)
    (left := l) (right := 360082) (by decide) hq leq rank278020431.ge h (c221 (433438,360082) (by decide))

private theorem w51 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 291614704)
    (h : Fc 8192 (q/2) = Fc 8192 142386573 + l) :
    15822332 - (403489 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 291614704) (start := Fc 8192 142386573)
    (left := l) (right := 403489) (by decide) hq leq rank291614703.ge h (c228 (275063,403489) (by decide))

private theorem w52 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 304876970)
    (h : Fc 8192 (q/2) = Fc 8192 148605339 + l) :
    16502082 - (452811 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 304876970) (start := Fc 8192 148605339)
    (left := l) (right := 452811) (by decide) hq leq rank304876969.ge h (c236 (163144,452811) (by decide))

private theorem w53 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 317792220)
    (h : Fc 8192 (q/2) = Fc 8192 154594405 + l) :
    17162633 - (508694 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 317792220) (start := Fc 8192 154594405)
    (left := l) (right := 508694) (by decide) hq leq rank317792219.ge h (c245 (107417,508694) (by decide))

private theorem w54 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 330342689)
    (h : Fc 8192 (q/2) = Fc 8192 160338751 + l) :
    17802763 - (572071 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 330342689) (start := Fc 8192 160338751)
    (left := l) (right := 572071) (by decide) hq leq rank330342688.ge h (c255 (114019,572071) (by decide))

private theorem w55 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 558942443)
    (h : Fc 8192 (q/2) = Fc 8192 274056250 + l) :
    29289789 - (650808 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 558942443) (start := Fc 8192 274056250)
    (left := l) (right := 650808) (by decide) hq leq rank558942442.ge h (c266 (172111,650808) (by decide))

private theorem w56 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 568393423)
    (h : Fc 8192 (q/2) = Fc 8192 280304799 + l) :
    29758692 - (467595 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 568393423) (start := Fc 8192 280304799)
    (left := l) (right := 467595) (by decide) hq leq rank568393422.ge h (c274 (221910,467595) (by decide))

private theorem w57 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 575012567)
    (h : Fc 8192 (q/2) = Fc 8192 284789274 + l) :
    30086937 - (326598 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 575012567) (start := Fc 8192 284789274)
    (left := l) (right := 326598) (by decide) hq leq rank575012566.ge h (c280 (95579,326598) (by decide))

private theorem w58 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 579640093)
    (h : Fc 8192 (q/2) = Fc 8192 287952232 + l) :
    30316350 - (224606 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 579640093) (start := Fc 8192 287952232)
    (left := l) (right := 224606) (by decide) hq leq rank579640092.ge h (c284 (294956,224606) (by decide))

private theorem w59 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 582868459)
    (h : Fc 8192 (q/2) = Fc 8192 290131656 + l) :
    30476350 - (156710 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 582868459) (start := Fc 8192 290131656)
    (left := l) (right := 156710) (by decide) hq leq rank582868458.ge h (c287 (254001,156710) (by decide))

private theorem w60 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 585127122)
    (h : Fc 8192 (q/2) = Fc 8192 291651656 + l) :
    30588171 - (109695 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 585127122) (start := Fc 8192 291651656)
    (left := l) (right := 109695) (by decide) hq leq rank585127121.ge h (c289 (387619,109695) (by decide))

private theorem w61 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 586683222)
    (h : Fc 8192 (q/2) = Fc 8192 292713955 + l) :
    30665262 - (75507 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 586683222) (start := Fc 8192 292713955)
    (left := l) (right := 75507) (by decide) hq leq rank586683221.ge h (c291 (103370,75507) (by decide))

private theorem w62 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 587763866)
    (h : Fc 8192 (q/2) = Fc 8192 293446320 + l) :
    30718699 - (52429 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 587763866) (start := Fc 8192 293446320)
    (left := l) (right := 52429) (by decide) hq leq rank587763865.ge h (c292 (435613,52429) (by decide))

private theorem w63 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 588505208)
    (h : Fc 8192 (q/2) = Fc 8192 293953971 + l) :
    30755347 - (35826 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 588505208) (start := Fc 8192 293953971)
    (left := l) (right := 35826) (by decide) hq leq rank588505207.ge h (c293 (298633,35826) (by decide))

private theorem w64 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 589008974)
    (h : Fc 8192 (q/2) = Fc 8192 294302127 + l) :
    30780275 - (24435 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589008974) (start := Fc 8192 294302127)
    (left := l) (right := 24435) (by decide) hq leq rank589008973.ge h (c294 (202360,24435) (by decide))

private theorem w65 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 589370734)
    (h : Fc 8192 (q/2) = Fc 8192 294538943 + l) :
    30798242 - (17587 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589370734) (start := Fc 8192 294538943)
    (left := l) (right := 17587) (by decide) hq leq rank589370733.ge h (c295 (146424,17587) (by decide))

private theorem w66 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 589625030)
    (h : Fc 8192 (q/2) = Fc 8192 294709630 + l) :
    30810849 - (12336 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589625030) (start := Fc 8192 294709630)
    (left := l) (right := 12336) (by decide) hq leq rank589625029.ge h (c296 (102885,12336) (by decide))

private theorem w67 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 589801407)
    (h : Fc 8192 (q/2) = Fc 8192 294829396 + l) :
    30819603 - (8583 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589801407) (start := Fc 8192 294829396)
    (left := l) (right := 8583) (by decide) hq leq rank589801406.ge h (c297 (71307,8583) (by decide))

private theorem w68 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 589929638)
    (h : Fc 8192 (q/2) = Fc 8192 294912559 + l) :
    30826029 - (6357 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589929638) (start := Fc 8192 294912559)
    (left := l) (right := 6357) (by decide) hq leq rank589929637.ge h (c298 (52260,6357) (by decide))

private theorem w69 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590022738)
    (h : Fc 8192 (q/2) = Fc 8192 294973606 + l) :
    30830676 - (4535 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590022738) (start := Fc 8192 294973606)
    (left := l) (right := 4535) (by decide) hq leq rank590022737.ge h (c299 (37763,4535) (by decide))

private theorem w70 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590088060)
    (h : Fc 8192 (q/2) = Fc 8192 295017753 + l) :
    30833913 - (3180 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590088060) (start := Fc 8192 295017753)
    (left := l) (right := 3180) (by decide) hq leq rank590088059.ge h (c300 (26277,3180) (by decide))

private theorem w71 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590138752)
    (h : Fc 8192 (q/2) = Fc 8192 295048504 + l) :
    30836402 - (2476 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590138752) (start := Fc 8192 295048504)
    (left := l) (right := 2476) (by decide) hq leq rank590138751.ge h (c301 (20872,2476) (by decide))

private theorem w72 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590171128)
    (h : Fc 8192 (q/2) = Fc 8192 295072150 + l) :
    30838010 - (1601 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590171128) (start := Fc 8192 295072150)
    (left := l) (right := 1601) (by decide) hq leq rank590171127.ge h (c302 (13414,1601) (by decide))

private theorem w73 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590190261)
    (h : Fc 8192 (q/2) = Fc 8192 295087426 + l) :
    30838962 - (940 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590190261) (start := Fc 8192 295087426)
    (left := l) (right := 940) (by decide) hq leq rank590190260.ge h (c303 (7704,940) (by decide))

private theorem w74 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590203086)
    (h : Fc 8192 (q/2) = Fc 8192 295096470 + l) :
    30839590 - (609 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590203086) (start := Fc 8192 295096470)
    (left := l) (right := 609) (by decide) hq leq rank590203085.ge h (c304 (5073,609) (by decide))

private theorem w75 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590213384)
    (h : Fc 8192 (q/2) = Fc 8192 295102436 + l) :
    30840115 - (509 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590213384) (start := Fc 8192 295102436)
    (left := l) (right := 509) (by decide) hq leq rank590213383.ge h (c305 (4256,509) (by decide))

private theorem w76 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590220585)
    (h : Fc 8192 (q/2) = Fc 8192 295107423 + l) :
    30840488 - (367 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590220585) (start := Fc 8192 295107423)
    (left := l) (right := 367) (by decide) hq leq rank590220584.ge h (c306 (2869,367) (by decide))

private theorem w77 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590227691)
    (h : Fc 8192 (q/2) = Fc 8192 295110967 + l) :
    30840829 - (338 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590227691) (start := Fc 8192 295110967)
    (left := l) (right := 338) (by decide) hq leq rank590227690.ge h (c307 (2878,338) (by decide))

private theorem w78 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590231643)
    (h : Fc 8192 (q/2) = Fc 8192 295114206 + l) :
    30841018 - (180 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590231643) (start := Fc 8192 295114206)
    (left := l) (right := 180) (by decide) hq leq rank590231642.ge h (c308 (1615,180) (by decide))

private theorem w79 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590233695)
    (h : Fc 8192 (q/2) = Fc 8192 295116002 + l) :
    30841121 - (99 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590233695) (start := Fc 8192 295116002)
    (left := l) (right := 99) (by decide) hq leq rank590233694.ge h (c309 (845,99) (by decide))

private theorem w80 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590235158)
    (h : Fc 8192 (q/2) = Fc 8192 295116980 + l) :
    30841202 - (77 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590235158) (start := Fc 8192 295116980)
    (left := l) (right := 77) (by decide) hq leq rank590235157.ge h (c310 (599,77) (by decide))

private theorem w81 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590236716)
    (h : Fc 8192 (q/2) = Fc 8192 295117712 + l) :
    30841279 - (76 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590236716) (start := Fc 8192 295117712)
    (left := l) (right := 76) (by decide) hq leq rank590236715.ge h (c311 (646,76) (by decide))

private theorem w82 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590237438)
    (h : Fc 8192 (q/2) = Fc 8192 295118481 + l) :
    30841307 - (26 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590237438) (start := Fc 8192 295118481)
    (left := l) (right := 26) (by decide) hq leq rank590237437.ge h (c312 (238,26) (by decide))

private theorem w83 {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ 590237762)
    (h : Fc 8192 (q/2) = Fc 8192 295118766 + l) :
    30841326 - (16 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590237762) (start := Fc 8192 295118766)
    (left := l) (right := 16) (by decide) hq leq rank590237761.ge h (c313 (115,16) (by decide))

private def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]

private theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨later (q := 286167) rank286166 (by decide),
   later (q := 685063) rank685062 (by decide),
   early (x := 1173174) (c := 89964) (by decide) (by decide) (c1 (62301,89964) (by decide)),
   early (x := 1742022) (c := 130012) (by decide) (by decide) (c1 (346725,130012) (by decide)),
   early (x := 2382790) (c := 174094) (by decide) (by decide) (c2 (142823,174094) (by decide)),
   early (x := 3088102) (c := 221677) (by decide) (by decide) (c2 (495479,221677) (by decide)),
   early (x := 3849430) (c := 272259) (by decide) (by decide) (c3 (351857,272259) (by decide)),
   early (x := 4658742) (c := 325219) (by decide) (by decide) (c4 (232227,325219) (by decide)),
   early (x := 5506102) (c := 380169) (by decide) (by decide) (c5 (131621,380169) (by decide)),
   early (x := 6385302) (c := 436451) (by decide) (by decide) (c6 (46935,436451) (by decide)),
   early (x := 7285814) (c := 493732) (by decide) (by decide) (c6 (497191,493732) (by decide)),
   early (x := 8202310) (c := 551433) (by decide) (by decide) (c7 (431153,551433) (by decide)),
   early (x := 9125526) (c := 609214) (by decide) (by decide) (c8 (368475,609214) (by decide)),
   early (x := 10050022) (c := 666684) (by decide) (by decide) (c9 (306437,666684) (by decide)),
   early (x := 10969542) (c := 723629) (by decide) (by decide) (c10 (241911,723629) (by decide)),
   early (x := 11880662) (c := 779704) (by decide) (by decide) (c11 (173185,779704) (by decide)),
   early (x := 12777862) (c := 834713) (by decide) (by decide) (c12 (97499,834713) (by decide)),
   early (x := 13658006) (c := 888239) (by decide) (by decide) (c13 (13285,888239) (by decide)),
   early (x := 14514422) (c := 940306) (by decide) (by decide) (c13 (441493,940306) (by decide)),
   early (x := 15347494) (c := 990694) (by decide) (by decide) (c14 (333743,990694) (by decide)),
   early (x := 16153702) (c := 1039327) (by decide) (by decide) (c15 (212561,1039327) (by decide)),
   early (x := 16931830) (c := 1086127) (by decide) (by decide) (c16 (77339,1086127) (by decide)),
   early (x := 17680630) (c := 1131164) (by decide) (by decide) (c16 (451739,1131164) (by decide)),
   early (x := 18401222) (c := 1174263) (by decide) (by decide) (c17 (287749,1174263) (by decide)),
   early (x := 19090806) (c := 1215424) (by decide) (by decide) (c18 (108255,1215424) (by decide)),
   early (x := 19749382) (c := 1254613) (by decide) (by decide) (c18 (437543,1254613) (by decide)),
   early (x := 20376406) (c := 1291936) (by decide) (by decide) (c19 (226769,1291936) (by decide)),
   early (x := 20973574) (c := 1327331) (by decide) (by decide) (c20 (1067,1327331) (by decide)),
   early (x := 21539894) (c := 1360912) (by decide) (by decide) (c20 (284227,1360912) (by decide)),
   early (x := 22077190) (c := 1392820) (by decide) (by decide) (c21 (28589,1392820) (by decide)),
   early (x := 22587718) (c := 1422861) (by decide) (by decide) (c21 (283853,1422861) (by decide)),
   early (x := 23068374) (c := 1451270) (by decide) (by decide) (c21 (524181,1451270) (by decide)),
   early (x := 23522918) (c := 1478030) (by decide) (by decide) (c22 (227167,1478030) (by decide)),
   early (x := 23951078) (c := 1503221) (by decide) (by decide) (c22 (441247,1503221) (by decide)),
   early (x := 24354134) (c := 1526986) (by decide) (by decide) (c23 (118489,1526986) (by decide)),
   early (x := 24734374) (c := 1549380) (by decide) (by decide) (c23 (308609,1549380) (by decide)),
   early (x := 25092678) (c := 1570354) (by decide) (by decide) (c23 (487761,1570354) (by decide)),
   early (x := 25428262) (c := 1589913) (by decide) (by decide) (c24 (131267,1589913) (by decide)),
   early (x := 25741206) (c := 1608282) (by decide) (by decide) (c24 (287739,1608282) (by decide)),
   early (x := 26035110) (c := 1625541) (by decide) (by decide) (c24 (434691,1625541) (by decide)),
   early (x := 26311254) (c := 1641672) (by decide) (by decide) (c25 (48477,1641672) (by decide)),
   early (x := 26569350) (c := 1656863) (by decide) (by decide) (c25 (177525,1656863) (by decide)),
   early (x := 26812406) (c := 1671019) (by decide) (by decide) (c25 (299053,1671019) (by decide)),
   early (x := 27038902) (c := 1684294) (by decide) (by decide) (c25 (412301,1684294) (by decide)),
   early (x := 27251302) (c := 1696720) (by decide) (by decide) (c25 (518501,1696720) (by decide)),
   early (x := 27450118) (c := 1708320) (by decide) (by decide) (c26 (93623,1708320) (by decide)),
   early (x := 27635718) (c := 1719181) (by decide) (by decide) (c26 (186423,1719181) (by decide)),
   early (x := 27809494) (c := 1729309) (by decide) (by decide) (c26 (273311,1729309) (by decide)),
   early (x := 27971542) (c := 1738772) (by decide) (by decide) (c26 (354335,1738772) (by decide)),
   early (x := 28122950) (c := 1747569) (by decide) (by decide) (c26 (430039,1747569) (by decide)),
   early (x := 28263702) (c := 1755788) (by decide) (by decide) (c26 (500415,1755788) (by decide)),
   early (x := 28395206) (c := 1763466) (by decide) (by decide) (c27 (41881,1763466) (by decide)),
   early (x := 28518054) (c := 1770647) (by decide) (by decide) (c27 (103305,1770647) (by decide)),
   early (x := 28632950) (c := 1777346) (by decide) (by decide) (c27 (160753,1777346) (by decide)),
   early (x := 28740134) (c := 1783574) (by decide) (by decide) (c27 (214345,1783574) (by decide)),
   early (x := 28839782) (c := 1789313) (by decide) (by decide) (c27 (264169,1789313) (by decide)),
   early (x := 28931606) (c := 1794693) (by decide) (by decide) (c27 (310081,1794693) (by decide)),
   early (x := 29017686) (c := 1799677) (by decide) (by decide) (c27 (353121,1799677) (by decide)),
   early (x := 29097430) (c := 1804296) (by decide) (by decide) (c27 (392993,1804296) (by decide)),
   early (x := 29171334) (c := 1808562) (by decide) (by decide) (c27 (429945,1808562) (by decide)),
   early (x := 29239590) (c := 1812495) (by decide) (by decide) (c27 (464073,1812495) (by decide)),
   early (x := 29302518) (c := 1816213) (by decide) (by decide) (c27 (495537,1816213) (by decide)),
   early (x := 29362006) (c := 1819730) (by decide) (by decide) (c28 (995,1819730) (by decide)),
   early (x := 29418278) (c := 1822959) (by decide) (by decide) (c28 (29131,1822959) (by decide)),
   early (x := 29469942) (c := 1825912) (by decide) (by decide) (c28 (54963,1825912) (by decide)),
   early (x := 29517190) (c := 1828666) (by decide) (by decide) (c28 (78587,1828666) (by decide)),
   early (x := 29561254) (c := 1831230) (by decide) (by decide) (c28 (100619,1831230) (by decide)),
   early (x := 29602278) (c := 1833629) (by decide) (by decide) (c28 (121131,1833629) (by decide)),
   early (x := 29640662) (c := 1835850) (by decide) (by decide) (c28 (140323,1835850) (by decide)),
   early (x := 29676198) (c := 1837932) (by decide) (by decide) (c28 (158091,1837932) (by decide)),
   early (x := 29709510) (c := 1839880) (by decide) (by decide) (c28 (174747,1839880) (by decide)),
   early (x := 29740678) (c := 1841732) (by decide) (by decide) (c28 (190331,1841732) (by decide)),
   early (x := 29770310) (c := 1843381) (by decide) (by decide) (c28 (205147,1843381) (by decide)),
   early (x := 29796694) (c := 1844902) (by decide) (by decide) (c28 (218339,1844902) (by decide)),
   early (x := 29821030) (c := 1846303) (by decide) (by decide) (c28 (230507,1846303) (by decide)),
   early (x := 29843446) (c := 1847609) (by decide) (by decide) (c28 (241715,1847609) (by decide)),
   early (x := 29864342) (c := 1848868) (by decide) (by decide) (c28 (252163,1848868) (by decide)),
   early (x := 29884486) (c := 1850056) (by decide) (by decide) (c28 (262235,1850056) (by decide)),
   early (x := 29903494) (c := 1851174) (by decide) (by decide) (c28 (271739,1851174) (by decide)),
   early (x := 29921382) (c := 1852207) (by decide) (by decide) (c28 (280683,1852207) (by decide)),
   early (x := 29937910) (c := 1853181) (by decide) (by decide) (c28 (288947,1853181) (by decide)),
   early (x := 29953494) (c := 1854124) (by decide) (by decide) (c28 (296739,1854124) (by decide)),
   early (x := 29968582) (c := 1854985) (by decide) (by decide) (c28 (304283,1854985) (by decide)),
   early (x := 29982358) (c := 1855783) (by decide) (by decide) (c28 (311171,1855783) (by decide)),
   early (x := 29995126) (c := 1856546) (by decide) (by decide) (c28 (317555,1856546) (by decide)),
   early (x := 30007334) (c := 1857266) (by decide) (by decide) (c28 (323659,1857266) (by decide)),
   early (x := 30018854) (c := 1857955) (by decide) (by decide) (c28 (329419,1857955) (by decide)),
   early (x := 30029878) (c := 1858593) (by decide) (by decide) (c28 (334931,1858593) (by decide)),
   early (x := 30040086) (c := 1859184) (by decide) (by decide) (c28 (340035,1859184) (by decide)),
   early (x := 30049542) (c := 1859737) (by decide) (by decide) (c28 (344763,1859737) (by decide)),
   early (x := 30058390) (c := 1860244) (by decide) (by decide) (c28 (349187,1860244) (by decide)),
   early (x := 30066502) (c := 1860723) (by decide) (by decide) (c28 (353243,1860723) (by decide)),
   early (x := 30074166) (c := 1861167) (by decide) (by decide) (c28 (357075,1861167) (by decide)),
   early (x := 30081270) (c := 1861595) (by decide) (by decide) (c28 (360627,1861595) (by decide)),
   early (x := 30088118) (c := 1862018) (by decide) (by decide) (c28 (364051,1862018) (by decide)),
   early (x := 30094886) (c := 1862406) (by decide) (by decide) (c28 (367435,1862406) (by decide)),
   early (x := 30101094) (c := 1862756) (by decide) (by decide) (c28 (370539,1862756) (by decide)),
   early (x := 30106694) (c := 1863069) (by decide) (by decide) (c28 (373339,1863069) (by decide)),
   early (x := 30111702) (c := 1863357) (by decide) (by decide) (c28 (375843,1863357) (by decide)),
   early (x := 30116310) (c := 1863610) (by decide) (by decide) (c28 (378147,1863610) (by decide)),
   early (x := 30120358) (c := 1863864) (by decide) (by decide) (c28 (380171,1863864) (by decide)),
   early (x := 30124422) (c := 1864085) (by decide) (by decide) (c28 (382203,1864085) (by decide)),
   early (x := 30127958) (c := 1864301) (by decide) (by decide) (c28 (383971,1864301) (by decide)),
   early (x := 30131414) (c := 1864513) (by decide) (by decide) (c28 (385699,1864513) (by decide)),
   early (x := 30134806) (c := 1864716) (by decide) (by decide) (c28 (387395,1864716) (by decide)),
   early (x := 30138054) (c := 1864905) (by decide) (by decide) (c28 (389019,1864905) (by decide)),
   early (x := 30141078) (c := 1865072) (by decide) (by decide) (c28 (390531,1865072) (by decide)),
   early (x := 30143750) (c := 1865247) (by decide) (by decide) (c28 (391867,1865247) (by decide)),
   early (x := 30146550) (c := 1865417) (by decide) (by decide) (c28 (393267,1865417) (by decide)),
   early (x := 30149270) (c := 1865582) (by decide) (by decide) (c28 (394627,1865582) (by decide)),
   early (x := 30151910) (c := 1865726) (by decide) (by decide) (c28 (395947,1865726) (by decide)),
   early (x := 30154214) (c := 1865855) (by decide) (by decide) (c28 (397099,1865855) (by decide)),
   early (x := 30156278) (c := 1865971) (by decide) (by decide) (c28 (398131,1865971) (by decide)),
   early (x := 30158134) (c := 1866090) (by decide) (by decide) (c28 (399059,1866090) (by decide)),
   early (x := 30160038) (c := 1866193) (by decide) (by decide) (c28 (400011,1866193) (by decide)),
   early (x := 30161686) (c := 1866279) (by decide) (by decide) (c28 (400835,1866279) (by decide)),
   early (x := 30163062) (c := 1866355) (by decide) (by decide) (c28 (401523,1866355) (by decide)),
   early (x := 30164278) (c := 1866422) (by decide) (by decide) (c28 (402131,1866422) (by decide)),
   early (x := 30165350) (c := 1866478) (by decide) (by decide) (c28 (402667,1866478) (by decide)),
   early (x := 30166246) (c := 1866526) (by decide) (by decide) (c28 (403115,1866526) (by decide)),
   early (x := 30167014) (c := 1866573) (by decide) (by decide) (c28 (403499,1866573) (by decide)),
   early (x := 30167766) (c := 1866618) (by decide) (by decide) (c28 (403875,1866618) (by decide)),
   early (x := 30168486) (c := 1866657) (by decide) (by decide) (c28 (404235,1866657) (by decide)),
   early (x := 30169110) (c := 1866684) (by decide) (by decide) (c28 (404547,1866684) (by decide)),
   early (x := 30169542) (c := 1866716) (by decide) (by decide) (c28 (404763,1866716) (by decide)),
   early (x := 30170054) (c := 1866749) (by decide) (by decide) (c28 (405019,1866749) (by decide)),
   early (x := 30170582) (c := 1866780) (by decide) (by decide) (c28 (405283,1866780) (by decide)),
   early (x := 30171078) (c := 1866807) (by decide) (by decide) (c28 (405531,1866807) (by decide)),
   early (x := 30171510) (c := 1866834) (by decide) (by decide) (c28 (405747,1866834) (by decide)),
   early (x := 30171942) (c := 1866859) (by decide) (by decide) (c28 (405963,1866859) (by decide)),
   early (x := 30172342) (c := 1866887) (by decide) (by decide) (c28 (406163,1866887) (by decide)),
   early (x := 30172790) (c := 1866917) (by decide) (by decide) (c28 (406387,1866917) (by decide)),
   early (x := 30173270) (c := 1866934) (by decide) (by decide) (c28 (406627,1866934) (by decide)),
   early (x := 30173542) (c := 1866949) (by decide) (by decide) (c28 (406763,1866949) (by decide)),
   early (x := 30173782) (c := 1866967) (by decide) (by decide) (c28 (406883,1866967) (by decide)),
   early (x := 30174070) (c := 1866987) (by decide) (by decide) (c28 (407027,1866987) (by decide)),
   early (x := 30174390) (c := 1867006) (by decide) (by decide) (c28 (407187,1867006) (by decide)),
   early (x := 30174694) (c := 1867025) (by decide) (by decide) (c28 (407339,1867025) (by decide)),
   early (x := 30174998) (c := 1867039) (by decide) (by decide) (c28 (407491,1867039) (by decide)),
   early (x := 30175222) (c := 1867052) (by decide) (by decide) (c28 (407603,1867052) (by decide)),
   early (x := 30175430) (c := 1867064) (by decide) (by decide) (c28 (407707,1867064) (by decide)),
   early (x := 30175622) (c := 1867072) (by decide) (by decide) (c28 (407803,1867072) (by decide)),
   early (x := 30175750) (c := 1867080) (by decide) (by decide) (c28 (407867,1867080) (by decide)),
   early (x := 30175878) (c := 1867088) (by decide) (by decide) (c28 (407931,1867088) (by decide)),
   early (x := 30176006) (c := 1867097) (by decide) (by decide) (c28 (407995,1867097) (by decide)),
   early (x := 30176150) (c := 1867108) (by decide) (by decide) (c28 (408067,1867108) (by decide)),
   early (x := 30176326) (c := 1867115) (by decide) (by decide) (c28 (408155,1867115) (by decide)),
   early (x := 30176438) (c := 1867125) (by decide) (by decide) (c28 (408211,1867125) (by decide)),
   early (x := 30176598) (c := 1867137) (by decide) (by decide) (c28 (408291,1867137) (by decide)),
   early (x := 30176790) (c := 1867149) (by decide) (by decide) (c28 (408387,1867149) (by decide)),
   early (x := 30176982) (c := 1867156) (by decide) (by decide) (c28 (408483,1867156) (by decide)),
   early (x := 30177094) (c := 1867163) (by decide) (by decide) (c28 (408539,1867163) (by decide)),
   early (x := 30177206) (c := 1867168) (by decide) (by decide) (c28 (408595,1867168) (by decide)),
   early (x := 30177286) (c := 1867174) (by decide) (by decide) (c28 (408635,1867174) (by decide)),
   early (x := 30177382) (c := 1867178) (by decide) (by decide) (c28 (408683,1867178) (by decide)),
   early (x := 30177446) (c := 1867182) (by decide) (by decide) (c28 (408715,1867182) (by decide)),
   early (x := 30177510) (c := 1867190) (by decide) (by decide) (c28 (408747,1867190) (by decide)),
   early (x := 30177638) (c := 1867200) (by decide) (by decide) (c28 (408811,1867200) (by decide)),
   early (x := 30177798) (c := 1867209) (by decide) (by decide) (c28 (408891,1867209) (by decide)),
   early (x := 30177942) (c := 1867217) (by decide) (by decide) (c28 (408963,1867217) (by decide)),
   early (x := 30178070) (c := 1867225) (by decide) (by decide) (c28 (409027,1867225) (by decide)),
   early (x := 30178198) (c := 1867228) (by decide) (by decide) (c28 (409091,1867228) (by decide)),
   early (x := 30178246) (c := 1867230) (by decide) (by decide) (c28 (409115,1867230) (by decide)),
   early (x := 30178278) (c := 1867232) (by decide) (by decide) (c28 (409131,1867232) (by decide)),
   early (x := 30178310) (c := 1867234) (by decide) (by decide) (c28 (409147,1867234) (by decide)),
   early (x := 30178342) (c := 1867236) (by decide) (by decide) (c28 (409163,1867236) (by decide)),
   early (x := 30178374) (c := 1867238) (by decide) (by decide) (c28 (409179,1867238) (by decide)),
   early (x := 30178406) (c := 1867240) (by decide) (by decide) (c28 (409195,1867240) (by decide)),
   early (x := 30178438) (c := 1867243) (by decide) (by decide) (c28 (409211,1867243) (by decide)),
   early (x := 30178486) (c := 1867248) (by decide) (by decide) (c28 (409235,1867248) (by decide)),
   early (x := 30178566) (c := 1867253) (by decide) (by decide) (c28 (409275,1867253) (by decide)),
   early (x := 30178646) (c := 1867258) (by decide) (by decide) (c28 (409315,1867258) (by decide)),
   early (x := 30178726) (c := 1867264) (by decide) (by decide) (c28 (409355,1867264) (by decide)),
   early (x := 30178822) (c := 1867271) (by decide) (by decide) (c28 (409403,1867271) (by decide)),
   early (x := 30178934) (c := 1867277) (by decide) (by decide) (c28 (409459,1867277) (by decide)),
   early (x := 30179030) (c := 1867281) (by decide) (by decide) (c28 (409507,1867281) (by decide)),
   early (x := 30179094) (c := 1867283) (by decide) (by decide) (c28 (409539,1867283) (by decide)),
   early (x := 30179126) (c := 1867285) (by decide) (by decide) (c28 (409555,1867285) (by decide)),
   early (x := 30179158) (c := 1867288) (by decide) (by decide) (c28 (409571,1867288) (by decide)),
   early (x := 30179206) (c := 1867291) (by decide) (by decide) (c28 (409595,1867291) (by decide)),
   early (x := 30179254) (c := 1867292) (by decide) (by decide) (c28 (409619,1867292) (by decide)),
   early (x := 30179270) (c := 1867293) (by decide) (by decide) (c28 (409627,1867293) (by decide)),
   early (x := 30179286) (c := 1867294) (by decide) (by decide) (c28 (409635,1867294) (by decide)), trivial⟩

theorem slope16 : 1868322 ≤ (step 16)^[850] 1 :=
  certified values16 (fromRanks 16 values16 (by decide +kernel) (allRanks_sound counts16))
    (by decide +kernel) (by decide +kernel)

private def values17 : List ℕ := [121734,261914,416751,583283,758756,940897,1127603,1316808,1506769,1696125,1883591,2067990,2248157,2423823,2594010,2758410,2916417,3068009,3212962,3351245,3482788,3607698,3725934,3837733,3943413,4013797,4080363,4143208,4202686,4259229,4312762,4363484,4411704,4457463,4500946,4542333,4581642,4619024,4654591,4688488,4721012,4752047,4781632,4809950,4836850,4862576,4887109,4910528,4932875,4954291,4974739,4994301,5013022,5030938,5048025,5064324,5079946,5094886,5109285,5123125,5136247,5148880,5160974,5172628,5183719,5194226,5204277,5213916,5223194,5232117,5240668,5248820,5256669,5264229,5271426,5278356,5285047,5291425,5297548,5303400,5309074,5314429,5319587,5324537,5329288,5333835,5338152,5342255,5346186,5349985,5353633,5357130,5360496,5363770,5366916,5369969,5372889,5375676,5378286,5380739,5383077,5385360,5387526,5389638,5391640,5393552,5395363,5397130,5398841,5400499,5402074,5403554,5405013,5406408,5407763,5409046,5410281,5411443,5412546,5413627,5414644,5415624,5416567,5417467,5418292,5419084,5419848,5420596,5421320,5422012,5422656,5423251,5423824,5424394,5424942,5425472,5425977,5426461,5426920,5427362,5427799,5428220,5428624,5429021,5429410,5429790,5430175,5430535,5430883,5431216,5431534,5431833,5432099,5432342,5432593,5432838,5433073,5433300,5433502,5433691,5433873,5434042,5434209,5434362,5434515,5434651,5434780,5434909,5435040,5435170,5435293,5435401,5435508,5435608,5435691,5435782,5435861,5435948,5436027,5436108,5436184,5436263,5436358,5436459,5436555,5436656,5436752,5436849,5436944,5437039,5437129,5437211,5437284,5437356,5437425,5437490,5437552,5437613,5437673,5437730,5437775,5437816,5437851,5437893,5437930,5437967,5438010,5438049,5438082,5438123,5438160,5438201,5438231,5438270,5438312,5438367,5438417,5438474,5438530,5438582,5438634,5438679,5438723,5438763,5438802,5438842,5438884,5438924,5438967,5439011,5439048,5439080,5439109,5439138,5439172,5439205,5439242,5439272,5439294,5439318,5439342,5439369,5439396,5439423,5439450,5439476,5439501,5439526,5439549,5439575,5439601,5439630,5439653,5439677,5439696,5439716,5439728,5439739,5439749,5439758,5439765,5439773,5439782,5439786,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439809,5439811,5439814,5439818,5439821,5439822,5439823,5439825,5439828,5439829,5439830,5439831]

private theorem counts17 : AllRanks (requirements 17 1 values17) :=
  ⟨early (x := 1608331) (c := 120706) (by decide) (by decide) (c1 (279880,120706) (by decide)),
   early (x := 3677792) (c := 260886) (by decide) (by decide) (c3 (266038,260886) (by decide)),
   early (x := 6060852) (c := 415723) (by decide) (by decide) (c5 (408996,415723) (by decide)),
   early (x := 8693081) (c := 582255) (by decide) (by decide) (c8 (152253,582255) (by decide)),
   early (x := 11524125) (c := 757728) (by decide) (by decide) (c10 (519203,757728) (by decide)),
   early (x := 14507166) (c := 939869) (by decide) (by decide) (c13 (437865,939869) (by decide)),
   early (x := 17603563) (c := 1126575) (by decide) (by decide) (c16 (413206,1126575) (by decide)),
   early (x := 20777565) (c := 1315780) (by decide) (by decide) (c19 (427349,1315780) (by decide)),
   early (x := 23994050) (c := 1505741) (by decide) (by decide) (c22 (462733,1505741) (by decide)),
   early (x := 27223387) (c := 1695097) (by decide) (by decide) (c25 (504544,1695097) (by decide)),
   early (x := 30442439) (c := 1882563) (by decide) (by decide) (c29 (16926,1882563) (by decide)),
   later (q := 33629362) rank33629361 (by decide),
   later (q := 36764145) rank36764144 (by decide),
   later (q := 39826984) rank39826983 (by decide),
   early (x := 42813305) (c := 2592982) (by decide) (by decide) (c40 (435213,2592982) (by decide)),
   early (x := 45706484) (c := 2757382) (by decide) (by decide) (c43 (308944,2757382) (by decide)),
   early (x := 48501284) (c := 2915389) (by decide) (by decide) (c46 (133486,2915389) (by decide)),
   later (q := 51187404) rank51187403 (by decide),
   early (x := 53764467) (c := 3211934) (by decide) (by decide) (c51 (143648,3211934) (by decide)),
   early (x := 56228668) (c := 3350217) (by decide) (by decide) (c53 (327176,3350217) (by decide)),
   early (x := 58579479) (c := 3481760) (by decide) (by decide) (c55 (454010,3481760) (by decide)),
   early (x := 60815710) (c := 3606670) (by decide) (by decide) (c57 (523553,3606670) (by decide)),
   early (x := 62939180) (c := 3724906) (by decide) (by decide) (c60 (12430,3724906) (by decide)),
   early (x := 64949192) (c := 3836705) (by decide) (by decide) (c61 (493150,3836705) (by decide)),
   early (x := 66849775) (c := 3942385) (by decide) (by decide) (c63 (394870,3942385) (by decide)),
   w1 (q := 68646336) (l := 24746) (by decide) (by decide) (c64 (223128,24746) (by decide)),
   w1 (q := 69842864) (l := 91312) (by decide) (by decide) (c65 (297106,91312) (by decide)),
   w1 (q := 70974486) (l := 154157) (by decide) (by decide) (c66 (338631,154157) (by decide)),
   w1 (q := 72042851) (l := 213635) (by decide) (by decide) (c67 (348527,213635) (by decide)),
   w1 (q := 73053977) (l := 270178) (by decide) (by decide) (c68 (329804,270178) (by decide)),
   w1 (q := 74015208) (l := 323711) (by decide) (by decide) (c69 (286134,323711) (by decide)),
   w1 (q := 74925269) (l := 374433) (by decide) (by decide) (c70 (216878,374433) (by decide)),
   w1 (q := 75787543) (l := 422653) (by decide) (by decide) (c71 (123729,422653) (by decide)),
   w1 (q := 76607283) (l := 468412) (by decide) (by decide) (c72 (9313,468412) (by decide)),
   w1 (q := 77385186) (l := 511895) (by decide) (by decide) (c72 (398265,511895) (by decide)),
   w1 (q := 78124397) (l := 553282) (by decide) (by decide) (c73 (243584,553282) (by decide)),
   w1 (q := 78827976) (l := 592591) (by decide) (by decide) (c74 (71088,592591) (by decide)),
   w1 (q := 79496229) (l := 629973) (by decide) (by decide) (c74 (405214,629973) (by decide)),
   w1 (q := 80131723) (l := 665540) (by decide) (by decide) (c75 (198675,665540) (by decide)),
   w1 (q := 80736362) (l := 699437) (by decide) (by decide) (c75 (500995,699437) (by decide)),
   w1 (q := 81312611) (l := 731961) (by decide) (by decide) (c76 (264833,731961) (by decide)),
   w1 (q := 81865519) (l := 762996) (by decide) (by decide) (c77 (17001,762996) (by decide)),
   w1 (q := 82393114) (l := 792581) (by decide) (by decide) (c77 (280799,792581) (by decide)),
   w1 (q := 82896059) (l := 820899) (by decide) (by decide) (c78 (7985,820899) (by decide)),
   w1 (q := 83377465) (l := 847799) (by decide) (by decide) (c78 (248688,847799) (by decide)),
   w1 (q := 83834765) (l := 873525) (by decide) (by decide) (c78 (477338,873525) (by decide)),
   w1 (q := 84272107) (l := 898058) (by decide) (by decide) (c79 (171723,898058) (by decide)),
   w1 (q := 84689168) (l := 921477) (by decide) (by decide) (c79 (380254,921477) (by decide)),
   w1 (q := 85087291) (l := 943824) (by decide) (by decide) (c80 (55029,943824) (by decide)),
   w1 (q := 85467190) (l := 965240) (by decide) (by decide) (c80 (244979,965240) (by decide)),
   w1 (q := 85831262) (l := 985688) (by decide) (by decide) (c80 (427015,985688) (by decide)),
   w1 (q := 86178878) (l := 1005250) (by decide) (by decide) (c81 (76537,1005250) (by decide)),
   w1 (q := 86511432) (l := 1023971) (by decide) (by decide) (c81 (242814,1023971) (by decide)),
   w1 (q := 86829689) (l := 1041887) (by decide) (by decide) (c81 (401942,1041887) (by decide)),
   w1 (q := 87134261) (l := 1058974) (by decide) (by decide) (c82 (29942,1058974) (by decide)),
   w1 (q := 87424740) (l := 1075273) (by decide) (by decide) (c82 (175182,1075273) (by decide)),
   w1 (q := 87701823) (l := 1090895) (by decide) (by decide) (c82 (313723,1090895) (by decide)),
   w1 (q := 87967397) (l := 1105835) (by decide) (by decide) (c82 (446510,1105835) (by decide)),
   w1 (q := 88221377) (l := 1120234) (by decide) (by decide) (c83 (49214,1120234) (by decide)),
   w1 (q := 88466160) (l := 1134074) (by decide) (by decide) (c83 (171606,1134074) (by decide)),
   w1 (q := 88701440) (l := 1147196) (by decide) (by decide) (c83 (289246,1147196) (by decide)),
   w1 (q := 88924514) (l := 1159829) (by decide) (by decide) (c83 (400783,1159829) (by decide)),
   w1 (q := 89139275) (l := 1171923) (by decide) (by decide) (c83 (508163,1171923) (by decide)),
   w1 (q := 89344873) (l := 1183577) (by decide) (by decide) (c84 (86676,1183577) (by decide)),
   w1 (q := 89542991) (l := 1194668) (by decide) (by decide) (c84 (185735,1194668) (by decide)),
   w1 (q := 89731538) (l := 1205175) (by decide) (by decide) (c84 (280009,1205175) (by decide)),
   w1 (q := 89910157) (l := 1215226) (by decide) (by decide) (c84 (369318,1215226) (by decide)),
   w1 (q := 90081024) (l := 1224865) (by decide) (by decide) (c84 (454752,1224865) (by decide)),
   w1 (q := 90244887) (l := 1234143) (by decide) (by decide) (c85 (12397,1234143) (by decide)),
   w1 (q := 90402613) (l := 1243066) (by decide) (by decide) (c85 (91260,1243066) (by decide)),
   w1 (q := 90554304) (l := 1251617) (by decide) (by decide) (c85 (167106,1251617) (by decide)),
   w1 (q := 90699671) (l := 1259769) (by decide) (by decide) (c85 (239789,1259769) (by decide)),
   w1 (q := 90838255) (l := 1267618) (by decide) (by decide) (c85 (309081,1267618) (by decide)),
   w1 (q := 90971688) (l := 1275178) (by decide) (by decide) (c85 (375798,1275178) (by decide)),
   w1 (q := 91100208) (l := 1282375) (by decide) (by decide) (c85 (440058,1282375) (by decide)),
   w1 (q := 91222557) (l := 1289305) (by decide) (by decide) (c85 (501232,1289305) (by decide)),
   w1 (q := 91340367) (l := 1295996) (by decide) (by decide) (c86 (35851,1295996) (by decide)),
   w1 (q := 91454114) (l := 1302374) (by decide) (by decide) (c86 (92725,1302374) (by decide)),
   w1 (q := 91562540) (l := 1308497) (by decide) (by decide) (c86 (146938,1308497) (by decide)),
   w1 (q := 91666631) (l := 1314349) (by decide) (by decide) (c86 (198983,1314349) (by decide)),
   w1 (q := 91766115) (l := 1320023) (by decide) (by decide) (c86 (248725,1320023) (by decide)),
   w1 (q := 91862573) (l := 1325378) (by decide) (by decide) (c86 (296954,1325378) (by decide)),
   w1 (q := 91953608) (l := 1330536) (by decide) (by decide) (c86 (342472,1330536) (by decide)),
   w1 (q := 92041294) (l := 1335486) (by decide) (by decide) (c86 (386315,1335486) (by decide)),
   w1 (q := 92125444) (l := 1340237) (by decide) (by decide) (c86 (428390,1340237) (by decide)),
   w1 (q := 92206211) (l := 1344784) (by decide) (by decide) (c86 (468773,1344784) (by decide)),
   w1 (q := 92283510) (l := 1349101) (by decide) (by decide) (c86 (507423,1349101) (by decide)),
   w1 (q := 92356899) (l := 1353204) (by decide) (by decide) (c87 (19831,1353204) (by decide)),
   w1 (q := 92426650) (l := 1357135) (by decide) (by decide) (c87 (54707,1357135) (by decide)),
   w1 (q := 92493477) (l := 1360934) (by decide) (by decide) (c87 (88120,1360934) (by decide)),
   w1 (q := 92558060) (l := 1364582) (by decide) (by decide) (c87 (120412,1364582) (by decide)),
   w1 (q := 92620076) (l := 1368079) (by decide) (by decide) (c87 (151420,1368079) (by decide)),
   w1 (q := 92679525) (l := 1371445) (by decide) (by decide) (c87 (181144,1371445) (by decide)),
   w1 (q := 92736747) (l := 1374719) (by decide) (by decide) (c87 (209755,1374719) (by decide)),
   w1 (q := 92792405) (l := 1377865) (by decide) (by decide) (c87 (237584,1377865) (by decide)),
   w1 (q := 92845887) (l := 1380918) (by decide) (by decide) (c87 (264325,1380918) (by decide)),
   w1 (q := 92897788) (l := 1383838) (by decide) (by decide) (c87 (290276,1383838) (by decide)),
   w1 (q := 92947428) (l := 1386625) (by decide) (by decide) (c87 (315096,1386625) (by decide)),
   w1 (q := 92994807) (l := 1389235) (by decide) (by decide) (c87 (338785,1389235) (by decide)),
   w1 (q := 93039177) (l := 1391688) (by decide) (by decide) (c87 (360970,1391688) (by decide)),
   w1 (q := 93080878) (l := 1394026) (by decide) (by decide) (c87 (381821,1394026) (by decide)),
   w1 (q := 93120624) (l := 1396309) (by decide) (by decide) (c87 (401694,1396309) (by decide)),
   w1 (q := 93159435) (l := 1398475) (by decide) (by decide) (c87 (421099,1398475) (by decide)),
   w1 (q := 93196257) (l := 1400587) (by decide) (by decide) (c87 (439510,1400587) (by decide)),
   w1 (q := 93232161) (l := 1402589) (by decide) (by decide) (c87 (457462,1402589) (by decide)),
   w1 (q := 93266195) (l := 1404501) (by decide) (by decide) (c87 (474479,1404501) (by decide)),
   w1 (q := 93298699) (l := 1406312) (by decide) (by decide) (c87 (490731,1406312) (by decide)),
   w1 (q := 93329486) (l := 1408079) (by decide) (by decide) (c87 (506125,1408079) (by decide)),
   w1 (q := 93359525) (l := 1409790) (by decide) (by decide) (c87 (521144,1409790) (by decide)),
   w1 (q := 93388612) (l := 1411448) (by decide) (by decide) (c88 (11402,1411448) (by decide)),
   w1 (q := 93416798) (l := 1413023) (by decide) (by decide) (c88 (25495,1413023) (by decide)),
   w1 (q := 93443573) (l := 1414503) (by decide) (by decide) (c88 (38882,1414503) (by decide)),
   w1 (q := 93468733) (l := 1415962) (by decide) (by decide) (c88 (51462,1415962) (by decide)),
   w1 (q := 93493536) (l := 1417357) (by decide) (by decide) (c88 (63864,1417357) (by decide)),
   w1 (q := 93517251) (l := 1418712) (by decide) (by decide) (c88 (75721,1418712) (by decide)),
   w1 (q := 93540286) (l := 1419995) (by decide) (by decide) (c88 (87239,1419995) (by decide)),
   w1 (q := 93562097) (l := 1421230) (by decide) (by decide) (c88 (98144,1421230) (by decide)),
   w1 (q := 93583092) (l := 1422392) (by decide) (by decide) (c88 (108642,1422392) (by decide)),
   w1 (q := 93602846) (l := 1423495) (by decide) (by decide) (c88 (118519,1423495) (by decide)),
   w1 (q := 93621597) (l := 1424576) (by decide) (by decide) (c88 (127894,1424576) (by decide)),
   w1 (q := 93639974) (l := 1425593) (by decide) (by decide) (c88 (137083,1425593) (by decide)),
   w1 (q := 93657263) (l := 1426573) (by decide) (by decide) (c88 (145727,1426573) (by decide)),
   w1 (q := 93673923) (l := 1427516) (by decide) (by decide) (c88 (154057,1427516) (by decide)),
   w1 (q := 93689954) (l := 1428416) (by decide) (by decide) (c88 (162073,1428416) (by decide)),
   w1 (q := 93705254) (l := 1429241) (by decide) (by decide) (c88 (169723,1429241) (by decide)),
   w1 (q := 93719279) (l := 1430033) (by decide) (by decide) (c88 (176735,1430033) (by decide)),
   w1 (q := 93732743) (l := 1430797) (by decide) (by decide) (c88 (183467,1430797) (by decide)),
   w1 (q := 93745731) (l := 1431545) (by decide) (by decide) (c88 (189961,1431545) (by decide)),
   w1 (q := 93758447) (l := 1432269) (by decide) (by decide) (c88 (196319,1432269) (by decide)),
   w1 (q := 93770755) (l := 1432961) (by decide) (by decide) (c88 (202473,1432961) (by decide)),
   w1 (q := 93782519) (l := 1433605) (by decide) (by decide) (c88 (208355,1433605) (by decide)),
   w1 (q := 93793467) (l := 1434200) (by decide) (by decide) (c88 (213829,1434200) (by decide)),
   w1 (q := 93803582) (l := 1434773) (by decide) (by decide) (c88 (218887,1434773) (by decide)),
   w1 (q := 93813323) (l := 1435343) (by decide) (by decide) (c88 (223757,1435343) (by decide)),
   w1 (q := 93823013) (l := 1435891) (by decide) (by decide) (c88 (228602,1435891) (by decide)),
   w1 (q := 93832329) (l := 1436421) (by decide) (by decide) (c88 (233260,1436421) (by decide)),
   w1 (q := 93841339) (l := 1436926) (by decide) (by decide) (c88 (237765,1436926) (by decide)),
   w1 (q := 93849924) (l := 1437410) (by decide) (by decide) (c88 (242058,1437410) (by decide)),
   w1 (q := 93858152) (l := 1437869) (by decide) (by decide) (c88 (246172,1437869) (by decide)),
   w1 (q := 93865955) (l := 1438311) (by decide) (by decide) (c88 (250073,1438311) (by decide)),
   w1 (q := 93873469) (l := 1438748) (by decide) (by decide) (c88 (253830,1438748) (by decide)),
   w1 (q := 93880898) (l := 1439169) (by decide) (by decide) (c88 (257545,1439169) (by decide)),
   w1 (q := 93888055) (l := 1439573) (by decide) (by decide) (c88 (261123,1439573) (by decide)),
   w1 (q := 93894923) (l := 1439970) (by decide) (by decide) (c88 (264557,1439970) (by decide)),
   w1 (q := 93901672) (l := 1440359) (by decide) (by decide) (c88 (267932,1440359) (by decide)),
   w1 (q := 93908285) (l := 1440739) (by decide) (by decide) (c88 (271238,1440739) (by decide)),
   w1 (q := 93914745) (l := 1441124) (by decide) (by decide) (c88 (274468,1441124) (by decide)),
   w1 (q := 93921290) (l := 1441484) (by decide) (by decide) (c88 (277741,1441484) (by decide)),
   w1 (q := 93927410) (l := 1441832) (by decide) (by decide) (c88 (280801,1441832) (by decide)),
   w1 (q := 93933326) (l := 1442165) (by decide) (by decide) (c88 (283759,1442165) (by decide)),
   w1 (q := 93938987) (l := 1442483) (by decide) (by decide) (c88 (286589,1442483) (by decide)),
   w1 (q := 93944393) (l := 1442782) (by decide) (by decide) (c88 (289292,1442782) (by decide)),
   w1 (q := 93949476) (l := 1443048) (by decide) (by decide) (c88 (291834,1443048) (by decide)),
   w1 (q := 93953998) (l := 1443291) (by decide) (by decide) (c88 (294095,1443291) (by decide)),
   w1 (q := 93958129) (l := 1443542) (by decide) (by decide) (c88 (296160,1443542) (by decide)),
   w1 (q := 93962396) (l := 1443787) (by decide) (by decide) (c88 (298294,1443787) (by decide)),
   w1 (q := 93966561) (l := 1444022) (by decide) (by decide) (c88 (300376,1444022) (by decide)),
   w1 (q := 93970556) (l := 1444249) (by decide) (by decide) (c88 (302374,1444249) (by decide)),
   w1 (q := 93974415) (l := 1444451) (by decide) (by decide) (c88 (304303,1444451) (by decide)),
   w1 (q := 93977849) (l := 1444640) (by decide) (by decide) (c88 (306020,1444640) (by decide)),
   w1 (q := 93981062) (l := 1444822) (by decide) (by decide) (c88 (307627,1444822) (by decide)),
   w1 (q := 93984156) (l := 1444991) (by decide) (by decide) (c88 (309174,1444991) (by decide)),
   w1 (q := 93987029) (l := 1445158) (by decide) (by decide) (c88 (310610,1445158) (by decide)),
   w1 (q := 93989868) (l := 1445311) (by decide) (by decide) (c88 (312030,1445311) (by decide)),
   w1 (q := 93992469) (l := 1445464) (by decide) (by decide) (c88 (313330,1445464) (by decide)),
   w1 (q := 93995070) (l := 1445600) (by decide) (by decide) (c88 (314631,1445600) (by decide)),
   w1 (q := 93997382) (l := 1445729) (by decide) (by decide) (c88 (315787,1445729) (by decide)),
   w1 (q := 93999575) (l := 1445858) (by decide) (by decide) (c88 (316883,1445858) (by decide)),
   w1 (q := 94001768) (l := 1445989) (by decide) (by decide) (c88 (317980,1445989) (by decide)),
   w1 (q := 94003995) (l := 1446119) (by decide) (by decide) (c88 (319093,1446119) (by decide)),
   w1 (q := 94006205) (l := 1446242) (by decide) (by decide) (c88 (320198,1446242) (by decide)),
   w1 (q := 94008296) (l := 1446350) (by decide) (by decide) (c88 (321244,1446350) (by decide)),
   w1 (q := 94010132) (l := 1446457) (by decide) (by decide) (c88 (322162,1446457) (by decide)),
   w1 (q := 94011951) (l := 1446557) (by decide) (by decide) (c88 (323071,1446557) (by decide)),
   w1 (q := 94013651) (l := 1446640) (by decide) (by decide) (c88 (323921,1446640) (by decide)),
   w1 (q := 94015062) (l := 1446731) (by decide) (by decide) (c88 (324627,1446731) (by decide)),
   w1 (q := 94016609) (l := 1446810) (by decide) (by decide) (c88 (325400,1446810) (by decide)),
   w1 (q := 94017952) (l := 1446897) (by decide) (by decide) (c88 (326072,1446897) (by decide)),
   w1 (q := 94019431) (l := 1446976) (by decide) (by decide) (c88 (326811,1446976) (by decide)),
   w1 (q := 94020774) (l := 1447057) (by decide) (by decide) (c88 (327483,1447057) (by decide)),
   w1 (q := 94022151) (l := 1447133) (by decide) (by decide) (c88 (328171,1447133) (by decide)),
   w1 (q := 94023443) (l := 1447212) (by decide) (by decide) (c88 (328817,1447212) (by decide)),
   w1 (q := 94024786) (l := 1447307) (by decide) (by decide) (c88 (329489,1447307) (by decide)),
   w1 (q := 94026401) (l := 1447408) (by decide) (by decide) (c88 (330296,1447408) (by decide)),
   w1 (q := 94028118) (l := 1447504) (by decide) (by decide) (c88 (331155,1447504) (by decide)),
   w1 (q := 94029750) (l := 1447605) (by decide) (by decide) (c88 (331971,1447605) (by decide)),
   w1 (q := 94031467) (l := 1447701) (by decide) (by decide) (c88 (332829,1447701) (by decide)),
   w1 (q := 94033099) (l := 1447798) (by decide) (by decide) (c88 (333645,1447798) (by decide)),
   w1 (q := 94034748) (l := 1447893) (by decide) (by decide) (c88 (334470,1447893) (by decide)),
   w1 (q := 94036363) (l := 1447988) (by decide) (by decide) (c88 (335277,1447988) (by decide)),
   w1 (q := 94037978) (l := 1448078) (by decide) (by decide) (c88 (336085,1448078) (by decide)),
   w1 (q := 94039508) (l := 1448160) (by decide) (by decide) (c88 (336850,1448160) (by decide)),
   w1 (q := 94040902) (l := 1448233) (by decide) (by decide) (c88 (337547,1448233) (by decide)),
   w1 (q := 94042143) (l := 1448305) (by decide) (by decide) (c88 (338167,1448305) (by decide)),
   w1 (q := 94043367) (l := 1448374) (by decide) (by decide) (c88 (338779,1448374) (by decide)),
   w1 (q := 94044540) (l := 1448439) (by decide) (by decide) (c88 (339366,1448439) (by decide)),
   w1 (q := 94045645) (l := 1448501) (by decide) (by decide) (c88 (339918,1448501) (by decide)),
   w1 (q := 94046699) (l := 1448562) (by decide) (by decide) (c88 (340445,1448562) (by decide)),
   w1 (q := 94047736) (l := 1448622) (by decide) (by decide) (c88 (340964,1448622) (by decide)),
   w1 (q := 94048756) (l := 1448679) (by decide) (by decide) (c88 (341474,1448679) (by decide)),
   w1 (q := 94049725) (l := 1448724) (by decide) (by decide) (c88 (341958,1448724) (by decide)),
   w1 (q := 94050490) (l := 1448765) (by decide) (by decide) (c88 (342341,1448765) (by decide)),
   w1 (q := 94051187) (l := 1448800) (by decide) (by decide) (c88 (342689,1448800) (by decide)),
   w1 (q := 94051782) (l := 1448842) (by decide) (by decide) (c88 (342987,1448842) (by decide)),
   w1 (q := 94052496) (l := 1448879) (by decide) (by decide) (c88 (343344,1448879) (by decide)),
   w1 (q := 94053125) (l := 1448916) (by decide) (by decide) (c88 (343658,1448916) (by decide)),
   w1 (q := 94053754) (l := 1448959) (by decide) (by decide) (c88 (343973,1448959) (by decide)),
   w1 (q := 94054485) (l := 1448998) (by decide) (by decide) (c88 (344338,1448998) (by decide)),
   w1 (q := 94055148) (l := 1449031) (by decide) (by decide) (c88 (344670,1449031) (by decide)),
   w1 (q := 94055709) (l := 1449072) (by decide) (by decide) (c88 (344950,1449072) (by decide)),
   w1 (q := 94056406) (l := 1449109) (by decide) (by decide) (c88 (345299,1449109) (by decide)),
   w1 (q := 94057035) (l := 1449150) (by decide) (by decide) (c88 (345613,1449150) (by decide)),
   w1 (q := 94057732) (l := 1449180) (by decide) (by decide) (c88 (345962,1449180) (by decide)),
   w1 (q := 94058242) (l := 1449219) (by decide) (by decide) (c88 (346217,1449219) (by decide)),
   w1 (q := 94058905) (l := 1449261) (by decide) (by decide) (c88 (346548,1449261) (by decide)),
   w1 (q := 94059619) (l := 1449316) (by decide) (by decide) (c88 (346905,1449316) (by decide)),
   w1 (q := 94060554) (l := 1449366) (by decide) (by decide) (c88 (347373,1449366) (by decide)),
   w1 (q := 94061404) (l := 1449423) (by decide) (by decide) (c88 (347798,1449423) (by decide)),
   w1 (q := 94062373) (l := 1449479) (by decide) (by decide) (c88 (348282,1449479) (by decide)),
   w1 (q := 94063325) (l := 1449531) (by decide) (by decide) (c88 (348758,1449531) (by decide)),
   w1 (q := 94064209) (l := 1449583) (by decide) (by decide) (c88 (349200,1449583) (by decide)),
   w1 (q := 94065093) (l := 1449628) (by decide) (by decide) (c88 (349642,1449628) (by decide)),
   w1 (q := 94065858) (l := 1449672) (by decide) (by decide) (c88 (350025,1449672) (by decide)),
   w1 (q := 94066606) (l := 1449712) (by decide) (by decide) (c88 (350399,1449712) (by decide)),
   w1 (q := 94067286) (l := 1449751) (by decide) (by decide) (c88 (350739,1449751) (by decide)),
   w1 (q := 94067949) (l := 1449791) (by decide) (by decide) (c88 (351070,1449791) (by decide)),
   w1 (q := 94068629) (l := 1449833) (by decide) (by decide) (c88 (351410,1449833) (by decide)),
   w1 (q := 94069343) (l := 1449873) (by decide) (by decide) (c88 (351767,1449873) (by decide)),
   w1 (q := 94070023) (l := 1449916) (by decide) (by decide) (c88 (352107,1449916) (by decide)),
   w1 (q := 94070754) (l := 1449960) (by decide) (by decide) (c88 (352473,1449960) (by decide)),
   w1 (q := 94071502) (l := 1449997) (by decide) (by decide) (c88 (352847,1449997) (by decide)),
   w1 (q := 94072131) (l := 1450029) (by decide) (by decide) (c88 (353161,1450029) (by decide)),
   w1 (q := 94072675) (l := 1450058) (by decide) (by decide) (c88 (353433,1450058) (by decide)),
   w1 (q := 94073168) (l := 1450087) (by decide) (by decide) (c88 (353680,1450087) (by decide)),
   w1 (q := 94073661) (l := 1450121) (by decide) (by decide) (c88 (353926,1450121) (by decide)),
   w1 (q := 94074239) (l := 1450154) (by decide) (by decide) (c88 (354215,1450154) (by decide)),
   w1 (q := 94074800) (l := 1450191) (by decide) (by decide) (c88 (354496,1450191) (by decide)),
   w1 (q := 94075429) (l := 1450221) (by decide) (by decide) (c88 (354810,1450221) (by decide)),
   w1 (q := 94075939) (l := 1450243) (by decide) (by decide) (c88 (355065,1450243) (by decide)),
   w1 (q := 94076313) (l := 1450267) (by decide) (by decide) (c88 (355252,1450267) (by decide)),
   w1 (q := 94076721) (l := 1450291) (by decide) (by decide) (c88 (355456,1450291) (by decide)),
   w1 (q := 94077129) (l := 1450318) (by decide) (by decide) (c88 (355660,1450318) (by decide)),
   w1 (q := 94077588) (l := 1450345) (by decide) (by decide) (c88 (355890,1450345) (by decide)),
   w1 (q := 94078047) (l := 1450372) (by decide) (by decide) (c88 (356119,1450372) (by decide)),
   w1 (q := 94078506) (l := 1450399) (by decide) (by decide) (c88 (356349,1450399) (by decide)),
   w1 (q := 94078965) (l := 1450425) (by decide) (by decide) (c88 (356578,1450425) (by decide)),
   w1 (q := 94079407) (l := 1450450) (by decide) (by decide) (c88 (356799,1450450) (by decide)),
   w1 (q := 94079832) (l := 1450475) (by decide) (by decide) (c88 (357012,1450475) (by decide)),
   w1 (q := 94080257) (l := 1450498) (by decide) (by decide) (c88 (357224,1450498) (by decide)),
   w1 (q := 94080648) (l := 1450524) (by decide) (by decide) (c88 (357420,1450524) (by decide)),
   w1 (q := 94081090) (l := 1450550) (by decide) (by decide) (c88 (357641,1450550) (by decide)),
   w1 (q := 94081532) (l := 1450579) (by decide) (by decide) (c88 (357862,1450579) (by decide)),
   w1 (q := 94082025) (l := 1450602) (by decide) (by decide) (c88 (358108,1450602) (by decide)),
   w1 (q := 94082416) (l := 1450626) (by decide) (by decide) (c88 (358304,1450626) (by decide)),
   w1 (q := 94082824) (l := 1450645) (by decide) (by decide) (c88 (358508,1450645) (by decide)),
   w1 (q := 94083147) (l := 1450665) (by decide) (by decide) (c88 (358669,1450665) (by decide)),
   w1 (q := 94083487) (l := 1450677) (by decide) (by decide) (c88 (358839,1450677) (by decide)),
   w1 (q := 94083691) (l := 1450688) (by decide) (by decide) (c88 (358941,1450688) (by decide)),
   w1 (q := 94083878) (l := 1450698) (by decide) (by decide) (c88 (359035,1450698) (by decide)),
   w1 (q := 94084048) (l := 1450707) (by decide) (by decide) (c88 (359120,1450707) (by decide)),
   w1 (q := 94084201) (l := 1450714) (by decide) (by decide) (c88 (359196,1450714) (by decide)),
   w1 (q := 94084320) (l := 1450722) (by decide) (by decide) (c88 (359256,1450722) (by decide)),
   w1 (q := 94084456) (l := 1450731) (by decide) (by decide) (c88 (359324,1450731) (by decide)),
   w1 (q := 94084609) (l := 1450735) (by decide) (by decide) (c88 (359400,1450735) (by decide)),
   w1 (q := 94084677) (l := 1450738) (by decide) (by decide) (c88 (359434,1450738) (by decide)),
   w1 (q := 94084728) (l := 1450741) (by decide) (by decide) (c88 (359460,1450741) (by decide)),
   w1 (q := 94084779) (l := 1450743) (by decide) (by decide) (c88 (359485,1450743) (by decide)),
   w1 (q := 94084813) (l := 1450745) (by decide) (by decide) (c88 (359502,1450745) (by decide)),
   w1 (q := 94084847) (l := 1450746) (by decide) (by decide) (c88 (359519,1450746) (by decide)),
   w1 (q := 94084864) (l := 1450748) (by decide) (by decide) (c88 (359528,1450748) (by decide)),
   w1 (q := 94084898) (l := 1450751) (by decide) (by decide) (c88 (359545,1450751) (by decide)),
   w1 (q := 94084949) (l := 1450755) (by decide) (by decide) (c88 (359570,1450755) (by decide)),
   later (q := 94085017) rank94085016 (by decide),
   w2 (q := 94085051) (l := 0) (by decide) (by decide) (by simp),
   w2 (q := 94085068) (l := 2) (by decide) (by decide) (c89 (9,2) (by decide)),
   w2 (q := 94085102) (l := 5) (by decide) (by decide) (c89 (26,5) (by decide)),
   w2 (q := 94085153) (l := 9) (by decide) (by decide) (c89 (51,9) (by decide)),
   w2 (q := 94085221) (l := 12) (by decide) (by decide) (c89 (85,12) (by decide)),
   w2 (q := 94085272) (l := 13) (by decide) (by decide) (c89 (111,13) (by decide)),
   w2 (q := 94085289) (l := 14) (by decide) (by decide) (c89 (119,14) (by decide)),
   w2 (q := 94085306) (l := 16) (by decide) (by decide) (c89 (128,16) (by decide)),
   w2 (q := 94085340) (l := 19) (by decide) (by decide) (c89 (145,19) (by decide)),
   w2 (q := 94085391) (l := 20) (by decide) (by decide) (c89 (170,20) (by decide)),
   w2 (q := 94085408) (l := 21) (by decide) (by decide) (c89 (179,21) (by decide)),
   w2 (q := 94085425) (l := 22) (by decide) (by decide) (c89 (187,22) (by decide)), trivial⟩

theorem slope17 : 5439831 ≤ (step 17)^[850] 1 :=
  certified values17 (fromRanks 17 values17 (by decide +kernel) (allRanks_sound counts17))
    (by decide +kernel) (by decide +kernel)

private def values18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,3989051,4352740,4719224,5089764,5446398,5809304,6162551,6505123,6836173,7155341,7466677,7761228,8043116,8312506,8568995,8813265,9023704,9242622,9449864,9645699,9834819,10028101,10210545,10383387,10546567,10684338,10828864,10964648,10982165,10984346,10986644,10989059,10991616,10994309,10997130,11000064,11003175,11006405,11009801,11013341,11017087,11020983,11025100,11029411,11033940,11038638,11043597,11048781,11054223,11059940,11065989,11072313,11078937,11085881,11093124,11100733,11108667,11117025,11125750,11134994,11144684,11154890,11165530,11176771,11188603,11200936,11213909,11227507,11241848,11256890,11272651,11289158,11306505,11324747,11343892,11364022,11385210,11407504,11430909,11455381,11481060,11508126,11536606,11566426,11597730,11630688,11665238,11701552,11739753,11779799,11822016,11866451,11913211,11962392,12014064,12068339,12125380,12175328,12175421,12175523,12175617,12175720,12175841,12175976,12176113,12176264,12176417,12176571,12176728,12176900,12177073,12177266,12177470,12177684,12177909,12178146,12178388,12178659,12178952,12179262,12179587,12179928,12180302,12180711,12181129,12181583,12182063,12182585,12183144,12183729,12184351,12185013,12185694,12186432,12187174,12187936,12188712,12189526,12190378,12191253,12192172,12193128,12194116,12195176,12196278,12197449,12198702,12199992,12201356,12202843,12204428,12206102,12207861,12209733,12211704,12213757,12215925,12218190,12220563,12223049,12225691,12228469,12231423,12234522,12237819,12241326,12245055,12248993,12253158,12257584,12262302,12267307,12272564,12278042,12283779,12289793,12296140,12302856,12309967,12317418,12325285,12333488,12342112,12351252,12360810,12370863,12381404,12392478,12404189,12416515,12429491,12443161,12457590,12472801,12488846,12505576,12523141,12541744,12561363,12582053,12603817,12626739,12650931,12674046,12683268,12693010,12703328,12714185,12725629,12737730,12750439,12763783,12777802,12792668,12808293,12813811,12819660,12825811,12832237,12838918,12846005,12853510,12861417,12869753,12878525,12887834,12895231,12895508,12895790,12896108,12896448,12896789,12897150,12897544,12897960,12898411,12898892,12899380,12899885,12900417,12900983,12901559,12902164,12902782,12903429,12904110,12904849,12905613,12906452,12907347,12908290,12909317,12910401,12911579,12912818,12914126,12915543,12916985,12918475,12920068,12921756,12923558,12925475,12927515,12929653,12931882,12934181,12936573,12939116,12941772,12944602,12947586,12950717,12954041,12957538,12961256,12965249,12969442,12972686,12974209,12975802,12977502,12979242,12981113,12983137,12985270,12987513,12989851,12992289,12994909,12995796,12996731,12997723,12998782,12999901,13001091,13002391,13003783,13005230,13006759,13008370,13010061,13010616,13011186,13011808,13012488,13013216,13013979,13014794,13015671,13016574,13017562,13018603,13019684,13020080,13020479,13020897,13021345,13021822,13022328,13022854,13023413,13024024,13024680,13025335,13025552,13025779,13026041,13026322,13026606,13026914,13027247,13027590,13027942,13028304,13028701,13029087,13029220,13029358,13029507,13029654,13029801,13029964,13030133,13030325,13030540,13030755,13030972,13031175,13031271,13031374,13031483,13031599,13031710,13031835,13031968,13032106,13032247,13032401,13032485,13032528,13032582,13032639,13032696,13032763,13032838,13032923,13033010,13033107,13033200,13033303,13033394,13033436,13033480,13033528,13033580,13033633,13033693,13033752,13033817,13033887,13033968,13034051,13034089,13034128,13034173,13034216,13034256,13034302,13034353,13034409,13034465,13034524,13034544,13034560,13034577,13034605,13034633,13034662,13034693,13034724,13034751,13034781,13034808,13034830,13034852,13034861,13034869,13034876,13034881,13034884,13034889,13034894,13034897,13034901,13034908,13034915,13034923,13034928,13034937,13034947,13034956,13034964,13034970,13034976,13034977,13034978,13034979,13034980,13034982,13034987,13034991,13034994,13034998,13035001,13035002,13035004,13035005,13035007,13035008,13035009,13035011,13035013,13035015,13035016,13035018,13035021,13035024,13035028,13035032,13035034,13035037,13035042,13035051,13035055,13035059,13035066,13035074,13035079,13035084,13035087,13035090,13035093,13035095,13035098,13035101,13035107,13035115,13035124,13035135,13035149,13035158,13035170,13035188,13035209,13035226,13035236,13035243,13035250,13035258,13035268,13035278,13035293,13035315,13035340,13035364,13035381,13035396,13035411,13035426,13035439,13035452,13035466,13035474,13035475,13035477,13035479,13035482,13035487,13035496,13035508,13035518,13035529,13035542,13035558,13035567,13035578,13035588,13035598,13035608,13035614,13035617]

private theorem counts18 : AllRanks (requirements 18 1 values18) :=
  ⟨early (x := 2930496) (c := 211131) (by decide) (by decide) (c2 (416676,211131) (by decide)),
   early (x := 6749340) (c := 459643) (by decide) (by decide) (c6 (228954,459643) (by decide)),
   early (x := 11222556) (c := 739230) (by decide) (by decide) (c10 (368418,739230) (by decide)),
   early (x := 16255122) (c := 1045435) (by decide) (by decide) (c15 (263271,1045435) (by decide)),
   early (x := 21766812) (c := 1374386) (by decide) (by decide) (c20 (397686,1374386) (by decide)),
   early (x := 27687930) (c := 1722187) (by decide) (by decide) (c26 (212529,1722187) (by decide)),
   early (x := 33948348) (c := 2085404) (by decide) (by decide) (c32 (197022,2085404) (by decide)),
   early (x := 40486254) (c := 2460435) (by decide) (by decide) (c38 (320259,2460435) (by decide)),
   early (x := 47236812) (c := 2844033) (by decide) (by decide) (c45 (25536,2844033) (by decide)),
   early (x := 54141576) (c := 3233120) (by decide) (by decide) (c51 (332202,3233120) (by decide)),
   early (x := 61145142) (c := 3625061) (by decide) (by decide) (c58 (163983,3625061) (by decide)),
   w1 (q := 68200081) (l := 0) (by decide) (by decide) (by simp),
   w1 (q := 74733397) (l := 363689) (by decide) (by decide) (c70 (120942,363689) (by decide)),
   w1 (q := 81279799) (l := 730173) (by decide) (by decide) (c76 (248427,730173) (by decide)),
   w1 (q := 87876511) (l := 1100713) (by decide) (by decide) (c82 (401067,1100713) (by decide)),
   w3 (q := 94546231) (l := 0) (by decide) (by decide) (by simp),
   w3 (q := 100965643) (l := 362906) (by decide) (by decide) (c96 (63990,362906) (by decide)),
   w4 (q := 107497951) (l := 194011) (by decide) (by decide) (c101 (134991,194011) (by decide)),
   w5 (q := 113856397) (l := 0) (by decide) (by decide) (by simp),
   w7 (q := 120022693) (l := 0) (by decide) (by decide) (by simp),
   w8 (q := 125981593) (l := 0) (by decide) (by decide) (by simp),
   w9 (q := 131726617) (l := 0) (by decide) (by decide) (by simp),
   w10 (q := 137330665) (l := 0) (by decide) (by decide) (by simp),
   w11 (q := 142632583) (l := 0) (by decide) (by decide) (by simp),
   w12 (q := 147706567) (l := 87106) (by decide) (by decide) (c118 (232071,87106) (by decide)),
   w13 (q := 152555587) (l := 0) (by decide) (by decide) (by simp),
   w14 (q := 157172389) (l := 0) (by decide) (by decide) (by simp),
   w15 (q := 161569249) (l := 59738) (by decide) (by decide) (c127 (517003,59738) (by decide)),
   w15 (q := 165357151) (l := 278656) (by decide) (by decide) (c131 (313810,278656) (by decide)),
   w16 (q := 169297675) (l := 0) (by decide) (by decide) (by simp),
   w17 (q := 173028031) (l := 0) (by decide) (by decide) (by simp),
   later (q := 176553061) rank176289900 (by decide),
   later (q := 179957221) rank179957220 (by decide),
   later (q := 183436297) rank183436296 (by decide),
   later (q := 186720289) rank186720288 (by decide),
   later (q := 189831445) rank189831444 (by decide),
   w19 (q := 192768685) (l := 0) (by decide) (by decide) (by simp),
   w19 (q := 195248563) (l := 144526) (by decide) (by decide) (c145 (191367,144526) (by decide)),
   w20 (q := 197850031) (l := 0) (by decide) (by decide) (by simp),
   later (q := 200294143) rank198152034 (by decide),
   w21 (q := 200609449) (l := 0) (by decide) (by decide) (by simp),
   w21 (q := 200648707) (l := 2298) (by decide) (by decide) (c147 (19629,2298) (by decide)),
   w21 (q := 200690071) (l := 4713) (by decide) (by decide) (c147 (40311,4713) (by decide)),
   w21 (q := 200733541) (l := 7270) (by decide) (by decide) (c147 (62046,7270) (by decide)),
   w21 (q := 200779567) (l := 9963) (by decide) (by decide) (c147 (85059,9963) (by decide)),
   w21 (q := 200828041) (l := 12784) (by decide) (by decide) (c147 (109296,12784) (by decide)),
   w21 (q := 200878819) (l := 15718) (by decide) (by decide) (c147 (134685,15718) (by decide)),
   w21 (q := 200931631) (l := 18829) (by decide) (by decide) (c147 (161091,18829) (by decide)),
   w21 (q := 200987629) (l := 22059) (by decide) (by decide) (c147 (189090,22059) (by decide)),
   w21 (q := 201045769) (l := 25455) (by decide) (by decide) (c147 (218160,25455) (by decide)),
   w21 (q := 201106897) (l := 28995) (by decide) (by decide) (c147 (248724,28995) (by decide)),
   w21 (q := 201170617) (l := 32741) (by decide) (by decide) (c147 (280584,32741) (by decide)),
   w21 (q := 201238045) (l := 36637) (by decide) (by decide) (c147 (314298,36637) (by decide)),
   w21 (q := 201308173) (l := 40754) (by decide) (by decide) (c147 (349362,40754) (by decide)),
   w21 (q := 201382279) (l := 45065) (by decide) (by decide) (c147 (386415,45065) (by decide)),
   w21 (q := 201459877) (l := 49594) (by decide) (by decide) (c147 (425214,49594) (by decide)),
   w21 (q := 201541399) (l := 54292) (by decide) (by decide) (c147 (465975,54292) (by decide)),
   w21 (q := 201625963) (l := 59251) (by decide) (by decide) (c147 (508257,59251) (by decide)),
   w21 (q := 201715225) (l := 64435) (by decide) (by decide) (c148 (28602,64435) (by decide)),
   w21 (q := 201808537) (l := 69877) (by decide) (by decide) (c148 (75258,69877) (by decide)),
   w21 (q := 201906493) (l := 75594) (by decide) (by decide) (c148 (124236,75594) (by decide)),
   w21 (q := 202009399) (l := 81643) (by decide) (by decide) (c148 (175689,81643) (by decide)),
   w21 (q := 202118281) (l := 87967) (by decide) (by decide) (c148 (230130,87967) (by decide)),
   w21 (q := 202232113) (l := 94591) (by decide) (by decide) (c148 (287046,94591) (by decide)),
   w21 (q := 202351345) (l := 101535) (by decide) (by decide) (c148 (346662,101535) (by decide)),
   w21 (q := 202476337) (l := 108778) (by decide) (by decide) (c148 (409158,108778) (by decide)),
   w21 (q := 202606711) (l := 116387) (by decide) (by decide) (c148 (474345,116387) (by decide)),
   w21 (q := 202743673) (l := 124321) (by decide) (by decide) (c149 (18540,124321) (by decide)),
   w21 (q := 202886485) (l := 132679) (by decide) (by decide) (c149 (89946,132679) (by decide)),
   w21 (q := 203036929) (l := 141404) (by decide) (by decide) (c149 (165168,141404) (by decide)),
   w21 (q := 203193979) (l := 150648) (by decide) (by decide) (c149 (243693,150648) (by decide)),
   w21 (q := 203360371) (l := 160338) (by decide) (by decide) (c149 (326889,160338) (by decide)),
   w21 (q := 203534791) (l := 170544) (by decide) (by decide) (c149 (414099,170544) (by decide)),
   w21 (q := 203718499) (l := 181184) (by decide) (by decide) (c149 (505953,181184) (by decide)),
   w21 (q := 203910019) (l := 192425) (by decide) (by decide) (c150 (77427,192425) (by decide)),
   w21 (q := 204112357) (l := 204257) (by decide) (by decide) (c150 (178596,204257) (by decide)),
   w21 (q := 204325333) (l := 216590) (by decide) (by decide) (c150 (285084,216590) (by decide)),
   w21 (q := 204547327) (l := 229563) (by decide) (by decide) (c150 (396081,229563) (by decide)),
   w21 (q := 204780841) (l := 243161) (by decide) (by decide) (c150 (512838,243161) (by decide)),
   w21 (q := 205025605) (l := 257502) (by decide) (by decide) (c151 (110934,257502) (by decide)),
   w21 (q := 205283743) (l := 272544) (by decide) (by decide) (c151 (240003,272544) (by decide)),
   w21 (q := 205554499) (l := 288305) (by decide) (by decide) (c151 (375381,288305) (by decide)),
   w21 (q := 205838197) (l := 304812) (by decide) (by decide) (c151 (517230,304812) (by decide)),
   w21 (q := 206135323) (l := 322159) (by decide) (by decide) (c152 (141507,322159) (by decide)),
   w21 (q := 206447569) (l := 340401) (by decide) (by decide) (c152 (297630,340401) (by decide)),
   w21 (q := 206775925) (l := 359546) (by decide) (by decide) (c152 (461808,359546) (by decide)),
   w21 (q := 207120535) (l := 379676) (by decide) (by decide) (c153 (109827,379676) (by decide)),
   w21 (q := 207482875) (l := 400864) (by decide) (by decide) (c153 (290997,400864) (by decide)),
   w21 (q := 207864259) (l := 423158) (by decide) (by decide) (c153 (481689,423158) (by decide)),
   w21 (q := 208265551) (l := 446563) (by decide) (by decide) (c154 (158049,446563) (by decide)),
   w21 (q := 208686841) (l := 471035) (by decide) (by decide) (c154 (368694,471035) (by decide)),
   w21 (q := 209127337) (l := 496714) (by decide) (by decide) (c155 (64656,496714) (by decide)),
   w21 (q := 209589559) (l := 523780) (by decide) (by decide) (c155 (295767,523780) (by decide)),
   w21 (q := 210076747) (l := 552260) (by decide) (by decide) (c156 (15075,552260) (by decide)),
   w21 (q := 210589387) (l := 582080) (by decide) (by decide) (c156 (271395,582080) (by decide)),
   w21 (q := 211126147) (l := 613384) (by decide) (by decide) (c157 (15489,613384) (by decide)),
   w21 (q := 211689619) (l := 646342) (by decide) (by decide) (c157 (297225,646342) (by decide)),
   w21 (q := 212282863) (l := 680892) (by decide) (by decide) (c158 (69561,680892) (by decide)),
   w21 (q := 212904763) (l := 717206) (by decide) (by decide) (c158 (380511,717206) (by decide)),
   w21 (q := 213558415) (l := 755407) (by decide) (by decide) (c159 (183051,755407) (by decide)),
   w21 (q := 214246033) (l := 795453) (by decide) (by decide) (c160 (2574,795453) (by decide)),
   w21 (q := 214966861) (l := 837670) (by decide) (by decide) (c160 (362988,837670) (by decide)),
   w21 (q := 215726767) (l := 882105) (by decide) (by decide) (c161 (218655,882105) (by decide)),
   w21 (q := 216526597) (l := 928865) (by decide) (by decide) (c162 (94284,928865) (by decide)),
   w21 (q := 217368277) (l := 978046) (by decide) (by decide) (c162 (515124,978046) (by decide)),
   w21 (q := 218253535) (l := 1029718) (by decide) (by decide) (c163 (433467,1029718) (by decide)),
   w21 (q := 219183631) (l := 1083993) (by decide) (by decide) (c164 (374229,1083993) (by decide)),
   w21 (q := 220160581) (l := 1141034) (by decide) (by decide) (c165 (338418,1141034) (by decide)),
   later (q := 221187319) rank221015415 (by decide),
   w22 (q := 222086383) (l := 0) (by decide) (by decide) (by simp),
   w22 (q := 222088057) (l := 102) (by decide) (by decide) (c167 (837,102) (by decide)),
   w22 (q := 222089893) (l := 196) (by decide) (by decide) (c167 (1755,196) (by decide)),
   w22 (q := 222091585) (l := 299) (by decide) (by decide) (c167 (2601,299) (by decide)),
   w22 (q := 222093439) (l := 420) (by decide) (by decide) (c167 (3528,420) (by decide)),
   w22 (q := 222095617) (l := 555) (by decide) (by decide) (c167 (4617,555) (by decide)),
   w22 (q := 222098047) (l := 692) (by decide) (by decide) (c167 (5832,692) (by decide)),
   w22 (q := 222100513) (l := 843) (by decide) (by decide) (c167 (7065,843) (by decide)),
   w22 (q := 222103231) (l := 996) (by decide) (by decide) (c167 (8424,996) (by decide)),
   w22 (q := 222105985) (l := 1150) (by decide) (by decide) (c167 (9801,1150) (by decide)),
   w22 (q := 222108757) (l := 1307) (by decide) (by decide) (c167 (11187,1307) (by decide)),
   w22 (q := 222111583) (l := 1479) (by decide) (by decide) (c167 (12600,1479) (by decide)),
   w22 (q := 222114679) (l := 1652) (by decide) (by decide) (c167 (14148,1652) (by decide)),
   w22 (q := 222117793) (l := 1845) (by decide) (by decide) (c167 (15705,1845) (by decide)),
   w22 (q := 222121267) (l := 2049) (by decide) (by decide) (c167 (17442,2049) (by decide)),
   w22 (q := 222124939) (l := 2263) (by decide) (by decide) (c167 (19278,2263) (by decide)),
   w22 (q := 222128791) (l := 2488) (by decide) (by decide) (c167 (21204,2488) (by decide)),
   w22 (q := 222132841) (l := 2725) (by decide) (by decide) (c167 (23229,2725) (by decide)),
   w22 (q := 222137107) (l := 2967) (by decide) (by decide) (c167 (25362,2967) (by decide)),
   w22 (q := 222141463) (l := 3238) (by decide) (by decide) (c167 (27540,3238) (by decide)),
   w22 (q := 222146341) (l := 3531) (by decide) (by decide) (c167 (29979,3531) (by decide)),
   w22 (q := 222151615) (l := 3841) (by decide) (by decide) (c167 (32616,3841) (by decide)),
   w22 (q := 222157195) (l := 4166) (by decide) (by decide) (c167 (35406,4166) (by decide)),
   w22 (q := 222163045) (l := 4507) (by decide) (by decide) (c167 (38331,4507) (by decide)),
   w22 (q := 222169183) (l := 4881) (by decide) (by decide) (c167 (41400,4881) (by decide)),
   w22 (q := 222175915) (l := 5290) (by decide) (by decide) (c167 (44766,5290) (by decide)),
   w22 (q := 222183277) (l := 5708) (by decide) (by decide) (c167 (48447,5708) (by decide)),
   w22 (q := 222190801) (l := 6162) (by decide) (by decide) (c167 (52209,6162) (by decide)),
   w22 (q := 222198973) (l := 6642) (by decide) (by decide) (c167 (56295,6642) (by decide)),
   w22 (q := 222207613) (l := 7164) (by decide) (by decide) (c167 (60615,7164) (by decide)),
   w22 (q := 222217009) (l := 7723) (by decide) (by decide) (c167 (65313,7723) (by decide)),
   w22 (q := 222227071) (l := 8308) (by decide) (by decide) (c167 (70344,8308) (by decide)),
   w22 (q := 222237601) (l := 8930) (by decide) (by decide) (c167 (75609,8930) (by decide)),
   w22 (q := 222248797) (l := 9592) (by decide) (by decide) (c167 (81207,9592) (by decide)),
   w22 (q := 222260713) (l := 10273) (by decide) (by decide) (c167 (87165,10273) (by decide)),
   w22 (q := 222272971) (l := 11011) (by decide) (by decide) (c167 (93294,11011) (by decide)),
   w22 (q := 222286255) (l := 11753) (by decide) (by decide) (c167 (99936,11753) (by decide)),
   w22 (q := 222299611) (l := 12515) (by decide) (by decide) (c167 (106614,12515) (by decide)),
   w22 (q := 222313327) (l := 13291) (by decide) (by decide) (c167 (113472,13291) (by decide)),
   w22 (q := 222327295) (l := 14105) (by decide) (by decide) (c167 (120456,14105) (by decide)),
   w22 (q := 222341947) (l := 14957) (by decide) (by decide) (c167 (127782,14957) (by decide)),
   w22 (q := 222357283) (l := 15832) (by decide) (by decide) (c167 (135450,15832) (by decide)),
   w22 (q := 222373033) (l := 16751) (by decide) (by decide) (c167 (143325,16751) (by decide)),
   w22 (q := 222389575) (l := 17707) (by decide) (by decide) (c167 (151596,17707) (by decide)),
   w22 (q := 222406783) (l := 18695) (by decide) (by decide) (c167 (160200,18695) (by decide)),
   w22 (q := 222424567) (l := 19755) (by decide) (by decide) (c167 (169092,19755) (by decide)),
   w22 (q := 222443647) (l := 20857) (by decide) (by decide) (c167 (178632,20857) (by decide)),
   w22 (q := 222463483) (l := 22028) (by decide) (by decide) (c167 (188550,22028) (by decide)),
   w22 (q := 222484561) (l := 23281) (by decide) (by decide) (c167 (199089,23281) (by decide)),
   w22 (q := 222507115) (l := 24571) (by decide) (by decide) (c167 (210366,24571) (by decide)),
   w22 (q := 222530335) (l := 25935) (by decide) (by decide) (c167 (221976,25935) (by decide)),
   w22 (q := 222554887) (l := 27422) (by decide) (by decide) (c167 (234252,27422) (by decide)),
   w22 (q := 222581653) (l := 29007) (by decide) (by decide) (c167 (247635,29007) (by decide)),
   w22 (q := 222610183) (l := 30681) (by decide) (by decide) (c167 (261900,30681) (by decide)),
   w22 (q := 222640315) (l := 32440) (by decide) (by decide) (c167 (276966,32440) (by decide)),
   w22 (q := 222671977) (l := 34312) (by decide) (by decide) (c167 (292797,34312) (by decide)),
   w22 (q := 222705673) (l := 36283) (by decide) (by decide) (c167 (309645,36283) (by decide)),
   w22 (q := 222741151) (l := 38336) (by decide) (by decide) (c167 (327384,38336) (by decide)),
   w22 (q := 222778105) (l := 40504) (by decide) (by decide) (c167 (345861,40504) (by decide)),
   w22 (q := 222817129) (l := 42769) (by decide) (by decide) (c167 (365373,42769) (by decide)),
   w22 (q := 222857899) (l := 45142) (by decide) (by decide) (c167 (385758,45142) (by decide)),
   w22 (q := 222900613) (l := 47628) (by decide) (by decide) (c167 (407115,47628) (by decide)),
   w22 (q := 222945361) (l := 50270) (by decide) (by decide) (c167 (429489,50270) (by decide)),
   w22 (q := 222992917) (l := 53048) (by decide) (by decide) (c167 (453267,53048) (by decide)),
   w22 (q := 223042921) (l := 56002) (by decide) (by decide) (c167 (478269,56002) (by decide)),
   w22 (q := 223096093) (l := 59101) (by decide) (by decide) (c167 (504855,59101) (by decide)),
   w22 (q := 223151875) (l := 62398) (by decide) (by decide) (c168 (8460,62398) (by decide)),
   w22 (q := 223211221) (l := 65905) (by decide) (by decide) (c168 (38133,65905) (by decide)),
   w22 (q := 223274347) (l := 69634) (by decide) (by decide) (c168 (69696,69634) (by decide)),
   w22 (q := 223341469) (l := 73572) (by decide) (by decide) (c168 (103257,73572) (by decide)),
   w22 (q := 223412353) (l := 77737) (by decide) (by decide) (c168 (138699,77737) (by decide)),
   w22 (q := 223487323) (l := 82163) (by decide) (by decide) (c168 (176184,82163) (by decide)),
   w22 (q := 223566991) (l := 86881) (by decide) (by decide) (c168 (216018,86881) (by decide)),
   w22 (q := 223651915) (l := 91886) (by decide) (by decide) (c168 (258480,91886) (by decide)),
   w22 (q := 223742005) (l := 97143) (by decide) (by decide) (c168 (303525,97143) (by decide)),
   w22 (q := 223836631) (l := 102621) (by decide) (by decide) (c168 (350838,102621) (by decide)),
   w22 (q := 223935235) (l := 108358) (by decide) (by decide) (c168 (400140,108358) (by decide)),
   w22 (q := 224038501) (l := 114372) (by decide) (by decide) (c168 (451773,114372) (by decide)),
   w22 (q := 224146753) (l := 120719) (by decide) (by decide) (c168 (505899,120719) (by decide)),
   w22 (q := 224260999) (l := 127435) (by decide) (by decide) (c169 (38736,127435) (by decide)),
   w22 (q := 224381887) (l := 134546) (by decide) (by decide) (c169 (99180,134546) (by decide)),
   w22 (q := 224509885) (l := 141997) (by decide) (by decide) (c169 (163179,141997) (by decide)),
   w22 (q := 224644003) (l := 149864) (by decide) (by decide) (c169 (230238,149864) (by decide)),
   w22 (q := 224785609) (l := 158067) (by decide) (by decide) (c169 (301041,158067) (by decide)),
   w22 (q := 224933263) (l := 166691) (by decide) (by decide) (c169 (374868,166691) (by decide)),
   w22 (q := 225088495) (l := 175831) (by decide) (by decide) (c169 (452484,175831) (by decide)),
   w22 (q := 225253015) (l := 185389) (by decide) (by decide) (c170 (10458,185389) (by decide)),
   w22 (q := 225425059) (l := 195442) (by decide) (by decide) (c170 (96480,195442) (by decide)),
   w22 (q := 225606013) (l := 205983) (by decide) (by decide) (c170 (186957,205983) (by decide)),
   w22 (q := 225795751) (l := 217057) (by decide) (by decide) (c170 (281826,217057) (by decide)),
   w22 (q := 225995083) (l := 228768) (by decide) (by decide) (c170 (381492,228768) (by decide)),
   w22 (q := 226205881) (l := 241094) (by decide) (by decide) (c170 (486891,241094) (by decide)),
   w22 (q := 226427749) (l := 254070) (by decide) (by decide) (c171 (73539,254070) (by decide)),
   w22 (q := 226661317) (l := 267740) (by decide) (by decide) (c171 (190323,267740) (by decide)),
   w22 (q := 226907377) (l := 282169) (by decide) (by decide) (c171 (313353,282169) (by decide)),
   w22 (q := 227167099) (l := 297380) (by decide) (by decide) (c171 (443214,297380) (by decide)),
   w22 (q := 227440897) (l := 313425) (by decide) (by decide) (c172 (55827,313425) (by decide)),
   w22 (q := 227729707) (l := 330155) (by decide) (by decide) (c172 (200232,330155) (by decide)),
   w22 (q := 228030847) (l := 347720) (by decide) (by decide) (c172 (350802,347720) (by decide)),
   w22 (q := 228347017) (l := 366323) (by decide) (by decide) (c172 (508887,366323) (by decide)),
   w22 (q := 228681871) (l := 385942) (by decide) (by decide) (c173 (152028,385942) (by decide)),
   w22 (q := 229035013) (l := 406632) (by decide) (by decide) (c173 (328599,406632) (by decide)),
   w22 (q := 229407433) (l := 428396) (by decide) (by decide) (c173 (514809,428396) (by decide)),
   w22 (q := 229799185) (l := 451318) (by decide) (by decide) (c174 (186399,451318) (by decide)),
   w22 (q := 230211781) (l := 475510) (by decide) (by decide) (c174 (392697,475510) (by decide)),
   later (q := 230647237) rank230605566 (by decide),
   w23 (q := 231063307) (l := 0) (by decide) (by decide) (by simp),
   w23 (q := 231229303) (l := 9742) (by decide) (by decide) (c176 (82998,9742) (by decide)),
   w23 (q := 231404659) (l := 20060) (by decide) (by decide) (c176 (170676,20060) (by decide)),
   w23 (q := 231590383) (l := 30917) (by decide) (by decide) (c176 (263538,30917) (by decide)),
   w23 (q := 231785809) (l := 42361) (by decide) (by decide) (c176 (361251,42361) (by decide)),
   w23 (q := 231991801) (l := 54462) (by decide) (by decide) (c176 (464247,54462) (by decide)),
   w23 (q := 232209619) (l := 67171) (by decide) (by decide) (c177 (48870,67171) (by decide)),
   w23 (q := 232438381) (l := 80515) (by decide) (by decide) (c177 (163251,80515) (by decide)),
   w23 (q := 232678573) (l := 94534) (by decide) (by decide) (c177 (283347,94534) (by decide)),
   w23 (q := 232930915) (l := 109400) (by decide) (by decide) (c177 (409518,109400) (by decide)),
   w23 (q := 233198503) (l := 125025) (by decide) (by decide) (c178 (19026,125025) (by decide)),
   w24 (q := 233479753) (l := 0) (by decide) (by decide) (by simp),
   w24 (q := 233579077) (l := 5849) (by decide) (by decide) (c179 (49662,5849) (by decide)),
   w24 (q := 233684359) (l := 12000) (by decide) (by decide) (c179 (102303,12000) (by decide)),
   w24 (q := 233795077) (l := 18426) (by decide) (by decide) (c179 (157662,18426) (by decide)),
   w24 (q := 233910745) (l := 25107) (by decide) (by decide) (c179 (215496,25107) (by decide)),
   w24 (q := 234031003) (l := 32194) (by decide) (by decide) (c179 (275625,32194) (by decide)),
   w24 (q := 234158569) (l := 39699) (by decide) (by decide) (c179 (339408,39699) (by decide)),
   w24 (q := 234293659) (l := 47606) (by decide) (by decide) (c179 (406953,47606) (by decide)),
   w24 (q := 234435985) (l := 55942) (by decide) (by decide) (c179 (478116,55942) (by decide)),
   w24 (q := 234586033) (l := 64714) (by decide) (by decide) (c180 (28854,64714) (by decide)),
   w24 (q := 234743929) (l := 74023) (by decide) (by decide) (c180 (107802,74023) (by decide)),
   later (q := 234911491) rank234868542 (by decide),
   w25 (q := 235044637) (l := 0) (by decide) (by decide) (by simp),
   w25 (q := 235049623) (l := 282) (by decide) (by decide) (c181 (2493,282) (by decide)),
   w25 (q := 235054699) (l := 600) (by decide) (by decide) (c181 (5031,600) (by decide)),
   w25 (q := 235060423) (l := 940) (by decide) (by decide) (c181 (7893,940) (by decide)),
   w25 (q := 235066543) (l := 1281) (by decide) (by decide) (c181 (10953,1281) (by decide)),
   w25 (q := 235072681) (l := 1642) (by decide) (by decide) (c181 (14022,1642) (by decide)),
   w25 (q := 235079179) (l := 2036) (by decide) (by decide) (c181 (17271,2036) (by decide)),
   w25 (q := 235086271) (l := 2452) (by decide) (by decide) (c181 (20817,2452) (by decide)),
   w25 (q := 235093759) (l := 2903) (by decide) (by decide) (c181 (24561,2903) (by decide)),
   w25 (q := 235101877) (l := 3384) (by decide) (by decide) (c181 (28620,3384) (by decide)),
   w25 (q := 235110535) (l := 3872) (by decide) (by decide) (c181 (32949,3872) (by decide)),
   w25 (q := 235119319) (l := 4377) (by decide) (by decide) (c181 (37341,4377) (by decide)),
   w25 (q := 235128409) (l := 4909) (by decide) (by decide) (c181 (41886,4909) (by decide)),
   w25 (q := 235137985) (l := 5475) (by decide) (by decide) (c181 (46674,5475) (by decide)),
   w25 (q := 235148173) (l := 6051) (by decide) (by decide) (c181 (51768,6051) (by decide)),
   w25 (q := 235158541) (l := 6656) (by decide) (by decide) (c181 (56952,6656) (by decide)),
   w25 (q := 235169431) (l := 7274) (by decide) (by decide) (c181 (62397,7274) (by decide)),
   w25 (q := 235180555) (l := 7921) (by decide) (by decide) (c181 (67959,7921) (by decide)),
   w25 (q := 235192201) (l := 8602) (by decide) (by decide) (c181 (73782,8602) (by decide)),
   w25 (q := 235204459) (l := 9341) (by decide) (by decide) (c181 (79911,9341) (by decide)),
   w25 (q := 235217761) (l := 10105) (by decide) (by decide) (c181 (86562,10105) (by decide)),
   w25 (q := 235231513) (l := 10944) (by decide) (by decide) (c181 (93438,10944) (by decide)),
   w25 (q := 235246615) (l := 11839) (by decide) (by decide) (c181 (100989,11839) (by decide)),
   w25 (q := 235262725) (l := 12782) (by decide) (by decide) (c181 (109044,12782) (by decide)),
   w25 (q := 235279699) (l := 13809) (by decide) (by decide) (c181 (117531,13809) (by decide)),
   w25 (q := 235298185) (l := 14893) (by decide) (by decide) (c181 (126774,14893) (by decide)),
   w25 (q := 235317697) (l := 16071) (by decide) (by decide) (c181 (136530,16071) (by decide)),
   w25 (q := 235338901) (l := 17310) (by decide) (by decide) (c181 (147132,17310) (by decide)),
   w25 (q := 235361203) (l := 18618) (by decide) (by decide) (c181 (158283,18618) (by decide)),
   w25 (q := 235384747) (l := 20035) (by decide) (by decide) (c181 (170055,20035) (by decide)),
   w25 (q := 235410253) (l := 21477) (by decide) (by decide) (c181 (182808,21477) (by decide)),
   w25 (q := 235436209) (l := 22967) (by decide) (by decide) (c181 (195786,22967) (by decide)),
   w25 (q := 235463029) (l := 24560) (by decide) (by decide) (c181 (209196,24560) (by decide)),
   w25 (q := 235491703) (l := 26248) (by decide) (by decide) (c181 (223533,26248) (by decide)),
   w25 (q := 235522087) (l := 28050) (by decide) (by decide) (c181 (238725,28050) (by decide)),
   w25 (q := 235554523) (l := 29967) (by decide) (by decide) (c181 (254943,29967) (by decide)),
   w25 (q := 235589029) (l := 32007) (by decide) (by decide) (c181 (272196,32007) (by decide)),
   w25 (q := 235625749) (l := 34145) (by decide) (by decide) (c181 (290556,34145) (by decide)),
   w25 (q := 235664233) (l := 36374) (by decide) (by decide) (c181 (309798,36374) (by decide)),
   w25 (q := 235704355) (l := 38673) (by decide) (by decide) (c181 (329859,38673) (by decide)),
   w25 (q := 235745737) (l := 41065) (by decide) (by decide) (c181 (350550,41065) (by decide)),
   w25 (q := 235788793) (l := 43608) (by decide) (by decide) (c181 (372078,43608) (by decide)),
   w25 (q := 235834567) (l := 46264) (by decide) (by decide) (c181 (394965,46264) (by decide)),
   w25 (q := 235882375) (l := 49094) (by decide) (by decide) (c181 (418869,49094) (by decide)),
   w25 (q := 235933315) (l := 52078) (by decide) (by decide) (c181 (444339,52078) (by decide)),
   w25 (q := 235987027) (l := 55209) (by decide) (by decide) (c181 (471195,55209) (by decide)),
   w25 (q := 236043385) (l := 58533) (by decide) (by decide) (c181 (499374,58533) (by decide)),
   w25 (q := 236103217) (l := 62030) (by decide) (by decide) (c182 (5004,62030) (by decide)),
   w25 (q := 236166163) (l := 65748) (by decide) (by decide) (c182 (36477,65748) (by decide)),
   w25 (q := 236233087) (l := 69741) (by decide) (by decide) (c182 (69939,69741) (by decide)),
   w25 (q := 236304961) (l := 73934) (by decide) (by decide) (c182 (105876,73934) (by decide)),
   later (q := 236380435) rank236360598 (by decide),
   w26 (q := 236438827) (l := 0) (by decide) (by decide) (by simp),
   w26 (q := 236466241) (l := 1593) (by decide) (by decide) (c183 (13707,1593) (by decide)),
   w26 (q := 236494915) (l := 3293) (by decide) (by decide) (c183 (28044,3293) (by decide)),
   w26 (q := 236525515) (l := 5033) (by decide) (by decide) (c183 (43344,5033) (by decide)),
   w26 (q := 236556835) (l := 6904) (by decide) (by decide) (c183 (59004,6904) (by decide)),
   w26 (q := 236590513) (l := 8928) (by decide) (by decide) (c183 (75843,8928) (by decide)),
   w26 (q := 236626945) (l := 11061) (by decide) (by decide) (c183 (94059,11061) (by decide)),
   w26 (q := 236665339) (l := 13304) (by decide) (by decide) (c183 (113256,13304) (by decide)),
   w26 (q := 236705713) (l := 15642) (by decide) (by decide) (c183 (133443,15642) (by decide)),
   w26 (q := 236747797) (l := 18080) (by decide) (by decide) (c183 (154485,18080) (by decide)),
   w26 (q := 236791681) (l := 20700) (by decide) (by decide) (c183 (176427,20700) (by decide)),
   w27 (q := 236838841) (l := 0) (by decide) (by decide) (by simp),
   w27 (q := 236854807) (l := 935) (by decide) (by decide) (c184 (7983,935) (by decide)),
   w27 (q := 236871637) (l := 1927) (by decide) (by decide) (c184 (16398,1927) (by decide)),
   w27 (q := 236889493) (l := 2986) (by decide) (by decide) (c184 (25326,2986) (by decide)),
   w27 (q := 236908555) (l := 4105) (by decide) (by decide) (c184 (34857,4105) (by decide)),
   w27 (q := 236928697) (l := 5295) (by decide) (by decide) (c184 (44928,5295) (by decide)),
   w27 (q := 236950117) (l := 6595) (by decide) (by decide) (c184 (55638,6595) (by decide)),
   w27 (q := 236973517) (l := 7987) (by decide) (by decide) (c184 (67338,7987) (by decide)),
   w27 (q := 236998573) (l := 9434) (by decide) (by decide) (c184 (79866,9434) (by decide)),
   w27 (q := 237024619) (l := 10963) (by decide) (by decide) (c184 (92889,10963) (by decide)),
   w27 (q := 237052141) (l := 12574) (by decide) (by decide) (c184 (106650,12574) (by decide)),
   w27 (q := 237081139) (l := 14265) (by decide) (by decide) (c184 (121149,14265) (by decide)),
   w28 (q := 237111577) (l := 0) (by decide) (by decide) (by simp),
   w28 (q := 237121567) (l := 570) (by decide) (by decide) (c185 (4995,570) (by decide)),
   w28 (q := 237131827) (l := 1192) (by decide) (by decide) (c185 (10125,1192) (by decide)),
   w28 (q := 237143023) (l := 1872) (by decide) (by decide) (c185 (15723,1872) (by decide)),
   w28 (q := 237155263) (l := 2600) (by decide) (by decide) (c185 (21843,2600) (by decide)),
   w28 (q := 237168367) (l := 3363) (by decide) (by decide) (c185 (28395,3363) (by decide)),
   w28 (q := 237182101) (l := 4178) (by decide) (by decide) (c185 (35262,4178) (by decide)),
   w28 (q := 237196771) (l := 5055) (by decide) (by decide) (c185 (42597,5055) (by decide)),
   w28 (q := 237212557) (l := 5958) (by decide) (by decide) (c185 (50490,5958) (by decide)),
   w28 (q := 237228811) (l := 6946) (by decide) (by decide) (c185 (58617,6946) (by decide)),
   w28 (q := 237246595) (l := 7987) (by decide) (by decide) (c185 (67509,7987) (by decide)),
   w28 (q := 237265333) (l := 9068) (by decide) (by decide) (c185 (76878,9068) (by decide)),
   w29 (q := 237284791) (l := 0) (by decide) (by decide) (by simp),
   w29 (q := 237291919) (l := 399) (by decide) (by decide) (c186 (3564,399) (by decide)),
   w29 (q := 237299101) (l := 817) (by decide) (by decide) (c186 (7155,817) (by decide)),
   w29 (q := 237306625) (l := 1265) (by decide) (by decide) (c186 (10917,1265) (by decide)),
   w29 (q := 237314689) (l := 1742) (by decide) (by decide) (c186 (14949,1742) (by decide)),
   w29 (q := 237323275) (l := 2248) (by decide) (by decide) (c186 (19242,2248) (by decide)),
   w29 (q := 237332383) (l := 2774) (by decide) (by decide) (c186 (23796,2774) (by decide)),
   w29 (q := 237341851) (l := 3333) (by decide) (by decide) (c186 (28530,3333) (by decide)),
   w29 (q := 237351913) (l := 3944) (by decide) (by decide) (c186 (33561,3944) (by decide)),
   w29 (q := 237362911) (l := 4600) (by decide) (by decide) (c186 (39060,4600) (by decide)),
   w29 (q := 237374719) (l := 5255) (by decide) (by decide) (c186 (44964,5255) (by decide)),
   w30 (q := 237386509) (l := 0) (by decide) (by decide) (by simp),
   w30 (q := 237390415) (l := 227) (by decide) (by decide) (c187 (1953,227) (by decide)),
   w30 (q := 237394501) (l := 489) (by decide) (by decide) (c187 (3996,489) (by decide)),
   w30 (q := 237399217) (l := 770) (by decide) (by decide) (c187 (6354,770) (by decide)),
   w30 (q := 237404275) (l := 1054) (by decide) (by decide) (c187 (8883,1054) (by decide)),
   w30 (q := 237409387) (l := 1362) (by decide) (by decide) (c187 (11439,1362) (by decide)),
   w30 (q := 237414931) (l := 1695) (by decide) (by decide) (c187 (14211,1695) (by decide)),
   w30 (q := 237420925) (l := 2038) (by decide) (by decide) (c187 (17208,2038) (by decide)),
   w30 (q := 237427099) (l := 2390) (by decide) (by decide) (c187 (20295,2390) (by decide)),
   w30 (q := 237433435) (l := 2752) (by decide) (by decide) (c187 (23463,2752) (by decide)),
   w30 (q := 237439951) (l := 3149) (by decide) (by decide) (c187 (26721,3149) (by decide)),
   later (q := 237447097) rank237446772 (by decide),
   w31 (q := 237454045) (l := 0) (by decide) (by decide) (by simp),
   w31 (q := 237456439) (l := 138) (by decide) (by decide) (c188 (1197,138) (by decide)),
   w31 (q := 237458923) (l := 287) (by decide) (by decide) (c188 (2439,287) (by decide)),
   w31 (q := 237461605) (l := 434) (by decide) (by decide) (c188 (3780,434) (by decide)),
   w31 (q := 237464251) (l := 581) (by decide) (by decide) (c188 (5103,581) (by decide)),
   w31 (q := 237466897) (l := 744) (by decide) (by decide) (c188 (6426,744) (by decide)),
   w31 (q := 237469831) (l := 913) (by decide) (by decide) (c188 (7893,913) (by decide)),
   w31 (q := 237472873) (l := 1105) (by decide) (by decide) (c188 (9414,1105) (by decide)),
   w31 (q := 237476329) (l := 1320) (by decide) (by decide) (c188 (11142,1320) (by decide)),
   w31 (q := 237480199) (l := 1535) (by decide) (by decide) (c188 (13077,1535) (by decide)),
   w31 (q := 237484069) (l := 1752) (by decide) (by decide) (c188 (15012,1752) (by decide)),
   later (q := 237487975) rank237487380 (by decide),
   w32 (q := 237491629) (l := 0) (by decide) (by decide) (by simp),
   w32 (q := 237493357) (l := 103) (by decide) (by decide) (c189 (864,103) (by decide)),
   w32 (q := 237495211) (l := 212) (by decide) (by decide) (c189 (1791,212) (by decide)),
   w32 (q := 237497173) (l := 328) (by decide) (by decide) (c189 (2772,328) (by decide)),
   w32 (q := 237499261) (l := 439) (by decide) (by decide) (c189 (3816,439) (by decide)),
   w32 (q := 237501259) (l := 564) (by decide) (by decide) (c189 (4815,564) (by decide)),
   w32 (q := 237503509) (l := 697) (by decide) (by decide) (c189 (5940,697) (by decide)),
   w32 (q := 237505903) (l := 835) (by decide) (by decide) (c189 (7137,835) (by decide)),
   w32 (q := 237508387) (l := 976) (by decide) (by decide) (c189 (8379,976) (by decide)),
   w32 (q := 237510925) (l := 1130) (by decide) (by decide) (c189 (9648,1130) (by decide)),
   later (q := 237513697) rank237512508 (by decide),
   w33 (q := 237515209) (l := 0) (by decide) (by decide) (by simp),
   w33 (q := 237515983) (l := 54) (by decide) (by decide) (c190 (387,54) (by decide)),
   w33 (q := 237516955) (l := 111) (by decide) (by decide) (c190 (873,111) (by decide)),
   w33 (q := 237517981) (l := 168) (by decide) (by decide) (c190 (1386,168) (by decide)),
   w33 (q := 237519007) (l := 235) (by decide) (by decide) (c190 (1899,235) (by decide)),
   w33 (q := 237520213) (l := 310) (by decide) (by decide) (c190 (2502,310) (by decide)),
   w33 (q := 237521563) (l := 395) (by decide) (by decide) (c190 (3177,395) (by decide)),
   w33 (q := 237523093) (l := 482) (by decide) (by decide) (c190 (3942,482) (by decide)),
   w33 (q := 237524659) (l := 579) (by decide) (by decide) (c190 (4725,579) (by decide)),
   w33 (q := 237526405) (l := 672) (by decide) (by decide) (c190 (5598,672) (by decide)),
   w33 (q := 237528079) (l := 775) (by decide) (by decide) (c190 (6435,775) (by decide)),
   later (q := 237529933) rank237529698 (by decide),
   w34 (q := 237531571) (l := 0) (by decide) (by decide) (by simp),
   w34 (q := 237532327) (l := 44) (by decide) (by decide) (c191 (378,44) (by decide)),
   w34 (q := 237533119) (l := 92) (by decide) (by decide) (c191 (774,92) (by decide)),
   w34 (q := 237533983) (l := 144) (by decide) (by decide) (c191 (1206,144) (by decide)),
   w34 (q := 237534919) (l := 197) (by decide) (by decide) (c191 (1674,197) (by decide)),
   w34 (q := 237535873) (l := 257) (by decide) (by decide) (c191 (2151,257) (by decide)),
   w34 (q := 237536953) (l := 316) (by decide) (by decide) (c191 (2691,316) (by decide)),
   w34 (q := 237538015) (l := 381) (by decide) (by decide) (c191 (3222,381) (by decide)),
   w34 (q := 237539185) (l := 451) (by decide) (by decide) (c191 (3807,451) (by decide)),
   w34 (q := 237540445) (l := 532) (by decide) (by decide) (c191 (4437,532) (by decide)),
   later (q := 237541903) rank237541812 (by decide),
   w35 (q := 237543397) (l := 0) (by decide) (by decide) (by simp),
   w35 (q := 237544081) (l := 39) (by decide) (by decide) (c192 (342,39) (by decide)),
   w35 (q := 237544783) (l := 84) (by decide) (by decide) (c192 (693,84) (by decide)),
   w35 (q := 237545593) (l := 127) (by decide) (by decide) (c192 (1098,127) (by decide)),
   w35 (q := 237546367) (l := 167) (by decide) (by decide) (c192 (1485,167) (by decide)),
   w35 (q := 237547087) (l := 213) (by decide) (by decide) (c192 (1845,213) (by decide)),
   w35 (q := 237547915) (l := 264) (by decide) (by decide) (c192 (2259,264) (by decide)),
   w35 (q := 237548833) (l := 320) (by decide) (by decide) (c192 (2718,320) (by decide)),
   w35 (q := 237549841) (l := 376) (by decide) (by decide) (c192 (3222,376) (by decide)),
   w35 (q := 237550849) (l := 435) (by decide) (by decide) (c192 (3726,435) (by decide)),
   later (q := 237551911) rank237551172 (by decide),
   w36 (q := 237552271) (l := 0) (by decide) (by decide) (by simp),
   w36 (q := 237552559) (l := 17) (by decide) (by decide) (c193 (144,17) (by decide)),
   w36 (q := 237552865) (l := 45) (by decide) (by decide) (c193 (297,45) (by decide)),
   w36 (q := 237553369) (l := 73) (by decide) (by decide) (c193 (549,73) (by decide)),
   w36 (q := 237553873) (l := 102) (by decide) (by decide) (c193 (801,102) (by decide)),
   w36 (q := 237554395) (l := 133) (by decide) (by decide) (c193 (1062,133) (by decide)),
   w36 (q := 237554953) (l := 164) (by decide) (by decide) (c193 (1341,164) (by decide)),
   w36 (q := 237555511) (l := 191) (by decide) (by decide) (c193 (1620,191) (by decide)),
   w36 (q := 237555997) (l := 221) (by decide) (by decide) (c193 (1863,221) (by decide)),
   w36 (q := 237556537) (l := 248) (by decide) (by decide) (c193 (2133,248) (by decide)),
   w36 (q := 237557023) (l := 270) (by decide) (by decide) (c193 (2376,270) (by decide)),
   later (q := 237557419) rank237557364 (by decide),
   w37 (q := 237557815) (l := 0) (by decide) (by decide) (by simp),
   w37 (q := 237557977) (l := 8) (by decide) (by decide) (c194 (81,8) (by decide)),
   w37 (q := 237558121) (l := 15) (by decide) (by decide) (c194 (153,15) (by decide)),
   w37 (q := 237558247) (l := 20) (by decide) (by decide) (c194 (216,20) (by decide)),
   w37 (q := 237558337) (l := 23) (by decide) (by decide) (c194 (261,23) (by decide)),
   w37 (q := 237558391) (l := 28) (by decide) (by decide) (c194 (288,28) (by decide)),
   w37 (q := 237558481) (l := 33) (by decide) (by decide) (c194 (333,33) (by decide)),
   w37 (q := 237558571) (l := 36) (by decide) (by decide) (c194 (378,36) (by decide)),
   w37 (q := 237558625) (l := 40) (by decide) (by decide) (c194 (405,40) (by decide)),
   w37 (q := 237558697) (l := 47) (by decide) (by decide) (c194 (441,47) (by decide)),
   w37 (q := 237558823) (l := 54) (by decide) (by decide) (c194 (504,54) (by decide)),
   w37 (q := 237558949) (l := 62) (by decide) (by decide) (c194 (567,62) (by decide)),
   w37 (q := 237559093) (l := 67) (by decide) (by decide) (c194 (639,67) (by decide)),
   w37 (q := 237559183) (l := 76) (by decide) (by decide) (c194 (684,76) (by decide)),
   w37 (q := 237559345) (l := 86) (by decide) (by decide) (c194 (765,86) (by decide)),
   w37 (q := 237559525) (l := 95) (by decide) (by decide) (c194 (855,95) (by decide)),
   w37 (q := 237559687) (l := 103) (by decide) (by decide) (c194 (936,103) (by decide)),
   w37 (q := 237559831) (l := 109) (by decide) (by decide) (c194 (1008,109) (by decide)),
   later (q := 237559939) rank237559938 (by decide),
   w38 (q := 237560047) (l := 0) (by decide) (by decide) (by simp),
   w38 (q := 237560065) (l := 1) (by decide) (by decide) (c195 (9,1) (by decide)),
   w38 (q := 237560083) (l := 2) (by decide) (by decide) (c195 (18,2) (by decide)),
   w38 (q := 237560101) (l := 3) (by decide) (by decide) (c195 (27,3) (by decide)),
   w38 (q := 237560119) (l := 5) (by decide) (by decide) (c195 (36,5) (by decide)),
   w38 (q := 237560155) (l := 10) (by decide) (by decide) (c195 (54,10) (by decide)),
   w38 (q := 237560245) (l := 14) (by decide) (by decide) (c195 (99,14) (by decide)),
   w38 (q := 237560317) (l := 17) (by decide) (by decide) (c195 (135,17) (by decide)),
   w38 (q := 237560371) (l := 21) (by decide) (by decide) (c195 (162,21) (by decide)),
   later (q := 237560443) rank237560442 (by decide),
   w39 (q := 237560497) (l := 0) (by decide) (by decide) (by simp),
   w39 (q := 237560515) (l := 2) (by decide) (by decide) (c196 (9,2) (by decide)),
   w39 (q := 237560551) (l := 3) (by decide) (by decide) (c196 (27,3) (by decide)),
   later (q := 237560569) rank237560568 (by decide),
   w40 (q := 237560605) (l := 0) (by decide) (by decide) (by simp),
   w40 (q := 237560623) (l := 1) (by decide) (by decide) (c197 (9,1) (by decide)),
   w40 (q := 237560641) (l := 3) (by decide) (by decide) (c197 (18,3) (by decide)),
   w40 (q := 237560677) (l := 5) (by decide) (by decide) (c197 (36,5) (by decide)),
   w40 (q := 237560713) (l := 7) (by decide) (by decide) (c197 (54,7) (by decide)),
   w40 (q := 237560749) (l := 8) (by decide) (by decide) (c197 (72,8) (by decide)),
   w40 (q := 237560767) (l := 10) (by decide) (by decide) (c197 (81,10) (by decide)),
   w40 (q := 237560803) (l := 13) (by decide) (by decide) (c197 (99,13) (by decide)),
   later (q := 237560857) rank237560856 (by decide),
   w41 (q := 237560911) (l := 0) (by decide) (by decide) (by simp),
   w41 (q := 237560983) (l := 4) (by decide) (by decide) (c198 (36,4) (by decide)),
   w41 (q := 237561055) (l := 6) (by decide) (by decide) (c198 (72,6) (by decide)),
   w41 (q := 237561091) (l := 9) (by decide) (by decide) (c198 (90,9) (by decide)),
   w41 (q := 237561145) (l := 14) (by decide) (by decide) (c198 (117,14) (by decide)),
   later (q := 237561235) rank237561234 (by decide),
   w42 (q := 237561397) (l := 0) (by decide) (by decide) (by simp),
   w42 (q := 237561469) (l := 4) (by decide) (by decide) (c199 (36,4) (by decide)),
   w42 (q := 237561541) (l := 11) (by decide) (by decide) (c199 (72,11) (by decide)),
   w42 (q := 237561667) (l := 19) (by decide) (by decide) (c199 (135,19) (by decide)),
   w42 (q := 237561811) (l := 24) (by decide) (by decide) (c199 (207,24) (by decide)),
   w42 (q := 237561901) (l := 29) (by decide) (by decide) (c199 (252,29) (by decide)),
   w42 (q := 237561991) (l := 32) (by decide) (by decide) (c199 (297,32) (by decide)),
   w42 (q := 237562045) (l := 35) (by decide) (by decide) (c199 (324,35) (by decide)),
   w42 (q := 237562099) (l := 38) (by decide) (by decide) (c199 (351,38) (by decide)),
   w42 (q := 237562153) (l := 40) (by decide) (by decide) (c199 (378,40) (by decide)),
   w42 (q := 237562189) (l := 43) (by decide) (by decide) (c199 (396,43) (by decide)),
   w42 (q := 237562243) (l := 46) (by decide) (by decide) (c199 (423,46) (by decide)),
   w42 (q := 237562297) (l := 52) (by decide) (by decide) (c199 (450,52) (by decide)),
   w42 (q := 237562405) (l := 60) (by decide) (by decide) (c199 (504,60) (by decide)),
   w42 (q := 237562549) (l := 69) (by decide) (by decide) (c199 (576,69) (by decide)),
   w42 (q := 237562711) (l := 80) (by decide) (by decide) (c199 (657,80) (by decide)),
   w42 (q := 237562909) (l := 94) (by decide) (by decide) (c199 (756,94) (by decide)),
   w43 (q := 237563161) (l := 0) (by decide) (by decide) (by simp),
   w43 (q := 237563323) (l := 12) (by decide) (by decide) (c200 (81,12) (by decide)),
   w43 (q := 237563539) (l := 30) (by decide) (by decide) (c200 (189,30) (by decide)),
   w43 (q := 237563863) (l := 51) (by decide) (by decide) (c200 (351,51) (by decide)),
   w43 (q := 237564241) (l := 68) (by decide) (by decide) (c200 (540,68) (by decide)),
   later (q := 237564547) rank237564456 (by decide),
   w44 (q := 237564727) (l := 0) (by decide) (by decide) (by simp),
   w44 (q := 237564853) (l := 7) (by decide) (by decide) (c201 (63,7) (by decide)),
   w44 (q := 237564979) (l := 15) (by decide) (by decide) (c201 (126,15) (by decide)),
   w44 (q := 237565123) (l := 25) (by decide) (by decide) (c201 (198,25) (by decide)),
   w44 (q := 237565303) (l := 35) (by decide) (by decide) (c201 (288,35) (by decide)),
   w44 (q := 237565483) (l := 50) (by decide) (by decide) (c201 (378,50) (by decide)),
   w44 (q := 237565753) (l := 72) (by decide) (by decide) (c201 (513,72) (by decide)),
   w44 (q := 237566149) (l := 97) (by decide) (by decide) (c201 (711,97) (by decide)),
   later (q := 237566599) rank237566472 (by decide),
   w45 (q := 237567031) (l := 0) (by decide) (by decide) (by simp),
   w45 (q := 237567337) (l := 15) (by decide) (by decide) (c202 (153,15) (by decide)),
   w45 (q := 237567607) (l := 30) (by decide) (by decide) (c202 (288,30) (by decide)),
   w45 (q := 237567877) (l := 45) (by decide) (by decide) (c202 (423,45) (by decide)),
   w45 (q := 237568147) (l := 58) (by decide) (by decide) (c202 (558,58) (by decide)),
   w45 (q := 237568381) (l := 71) (by decide) (by decide) (c202 (675,71) (by decide)),
   w45 (q := 237568615) (l := 85) (by decide) (by decide) (c202 (792,85) (by decide)),
   later (q := 237568867) rank237568722 (by decide),
   w46 (q := 237569011) (l := 0) (by decide) (by decide) (by simp),
   w46 (q := 237569029) (l := 2) (by decide) (by decide) (c203 (9,2) (by decide)),
   w46 (q := 237569065) (l := 4) (by decide) (by decide) (c203 (27,4) (by decide)),
   w46 (q := 237569101) (l := 7) (by decide) (by decide) (c203 (45,7) (by decide)),
   w46 (q := 237569155) (l := 12) (by decide) (by decide) (c203 (72,12) (by decide)),
   w46 (q := 237569245) (l := 21) (by decide) (by decide) (c203 (117,21) (by decide)),
   w46 (q := 237569407) (l := 33) (by decide) (by decide) (c203 (198,33) (by decide)),
   w46 (q := 237569623) (l := 43) (by decide) (by decide) (c203 (306,43) (by decide)),
   w46 (q := 237569803) (l := 54) (by decide) (by decide) (c203 (396,54) (by decide)),
   w46 (q := 237570001) (l := 67) (by decide) (by decide) (c203 (495,67) (by decide)),
   w46 (q := 237570235) (l := 83) (by decide) (by decide) (c203 (612,83) (by decide)),
   later (q := 237570523) rank237570324 (by decide),
   w47 (q := 237570685) (l := 0) (by decide) (by decide) (by simp),
   w47 (q := 237570883) (l := 10) (by decide) (by decide) (c204 (99,10) (by decide)),
   w47 (q := 237571063) (l := 20) (by decide) (by decide) (c204 (189,20) (by decide)),
   w47 (q := 237571243) (l := 30) (by decide) (by decide) (c204 (279,30) (by decide)),
   w47 (q := 237571423) (l := 36) (by decide) (by decide) (c204 (369,36) (by decide)),
   w47 (q := 237571531) (l := 39) (by decide) (by decide) (c204 (423,39) (by decide)), trivial⟩

theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=
  certified values18 (fromRanks 18 values18 (by decide +kernel) (allRanks_sound counts18))
    (by decide +kernel) (by decide +kernel)

private def values19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4554842,5254190,5968540,6712801,7470590,8225400,8963966,9734955,10510897,11179678,11921325,12674046,13389668,14087266,14764237,15418844,16049272,16653940,17230693,17802764,18422342,19020823,19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931,25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28638982,28655805,28675059,28696993,28722055,28750709,28783444,28820939,28863665,28912460,28968313,29031907,29104477,29187337,29281945,29291098,29301622,29313569,29327168,29342582,29360221,29380475,29403589,29429910,29459958,29494327,29533407,29578148,29629255,29687481,29753995,29760340,29767578,29775795,29785107,29795755,29807844,29821663,29837439,29855498,29876104,29899607,29926458,29957189,29992350,30032457,30078286,30086938,30091745,30097226,30103465,30110556,30118686,30127970,30138645,30150865,30164788,30180774,30198964,30219663,30243381,30270375,30301352,30316351,30319641,30323465,30327793,30332740,30338341,30344805,30352160,30360571,30370116,30381009,30393473,30407778,30424074,30442700,30464024,30476351,30478477,30480945,30483793,30487045,30490841,30495189,30500170,30505846,30512342,30519770,30528208,30537805,30548747,30561279,30575572,30588172,30589756,30591579,30593688,30596108,30598898,30602078,30605745,30609939,30614679,30620073,30626183,30633113,30641041,30650088,30660494,30665263,30666271,30667428,30668762,30670264,30671934,30673859,30676081,30678623,30681526,30684836,30688614,30692938,30697929,30703632,30710141,30717579,30718700,30719522,30720469,30721514,30722734,30724130,30725726,30727476,30729506,30731785,30734427,30737422,30740836,30744746,30749181,30754266,30755348,30755841,30756382,30756986,30757674,30758466,30759333,30760333,30761478,30762795,30764277,30766003,30768013,30770302,30772937,30775964,30779457,30780276,30780656,30781081,30781561,30782114,30782738,30783450,30784259,30785181,30786243,30787478,30788904,30790503,30792337,30794432,30796792,30798243,30798514,30798815,30799151,30799527,30799971,30800489,30801088,30801781,30802569,30803439,30804445,30805557,30806854,30808320,30809996,30810850,30811021,30811219,30811433,30811703,30812019,30812375,30812770,30813202,30813723,30814306,30814988,30815738,30816605,30817622,30818754,30819604,30819673,30819752,30819840,30819949,30820064,30820205,30820373,30820582,30820830,30821102,30821422,30821807,30822249,30822788,30823382,30824047,30824826,30825715,30826030,30826142,30826266,30826412,30826584,30826780,30826990,30827222,30827490,30827806,30828167,30828585,30829056,30829610,30830251,30830677,30830734,30830801,30830867,30830933,30831022,30831120,30831227,30831355,30831487,30831647,30831825,30832038,30832284,30832574,30832900,30833283,30833732,30833914,30833927,30833942,30833957,30833974,30833994,30834010,30834028,30834050,30834084,30834116,30834148,30834192,30834235,30834272,30834317,30834361,30834406,30834453,30834500,30834557,30834619,30834696,30834781,30834875,30834986,30835111,30835269,30835435,30835624,30835839,30836093,30836388,30836403,30836410,30836419,30836431,30836443,30836460,30836478,30836498,30836520,30836537,30836552,30836573,30836594,30836621,30836648,30836681,30836716,30836757,30836804,30836865,30836931,30837005,30837094,30837186,30837299,30837441,30837601,30837777,30837973,30838011,30838023,30838039,30838061,30838088,30838118,30838151,30838182,30838216,30838258,30838302,30838357,30838411,30838472,30838549,30838637,30838736,30838850,30838963,30838982,30839007,30839036,30839069,30839112,30839155,30839195,30839242,30839299,30839359,30839427,30839508,30839591,30839607,30839628,30839651,30839678,30839708,30839743,30839784,30839829,30839885,30839953,30840026,30840104,30840116,30840122,30840133,30840153,30840178,30840209,30840247,30840283,30840331,30840394,30840461,30840489,30840492,30840496,30840501,30840508,30840514,30840524,30840538,30840552,30840567,30840583,30840596,30840607,30840620,30840631,30840642,30840651,30840664,30840681,30840699,30840722,30840749,30840784,30840820,30840830,30840839,30840848,30840856,30840866,30840880,30840895,30840912,30840929,30840942,30840958,30840975,30840994,30841014,30841019,30841023,30841029,30841037,30841046,30841052,30841059,30841067,30841075,30841085,30841097,30841110,30841122,30841126,30841128,30841129,30841131,30841132,30841133,30841135,30841139,30841142,30841146,30841149,30841155,30841163,30841171,30841182,30841199,30841204,30841212,30841220,30841228,30841237,30841243,30841249,30841255,30841262,30841271,30841280,30841282,30841284,30841286,30841289,30841293,30841297,30841300,30841303,30841305,30841308,30841310,30841311]

private theorem counts19 : AllRanks (requirements 19 1 values19) :=
  ⟨early (x := 4252661) (c := 298735) (by decide) (by decide) (c4 (29187,298735) (by decide)),
   early (x := 9948139) (c := 660382) (by decide) (by decide) (c9 (255496,660382) (by decide)),
   early (x := 16819432) (c := 1079422) (by decide) (by decide) (c16 (21140,1079422) (by decide)),
   early (x := 24781192) (c := 1552140) (by decide) (by decide) (c23 (332018,1552140) (by decide)),
   early (x := 33762834) (c := 2074698) (by decide) (by decide) (c32 (104265,2074698) (by decide)),
   early (x := 43691436) (c := 2642797) (by decide) (by decide) (c41 (349992,2642797) (by decide)),
   early (x := 54485317) (c := 3252302) (by decide) (by decide) (c51 (504073,3252302) (by decide)),
   early (x := 66065912) (c := 3898814) (by decide) (by decide) (c63 (2938,3898814) (by decide)),
   w1 (q := 78349641) (l := 565791) (by decide) (by decide) (c73 (356206,565791) (by decide)),
   w1 (q := 90794641) (l := 1265139) (by decide) (by decide) (c85 (287274,1265139) (by decide)),
   w4 (q := 104082253) (l := 0) (by decide) (by decide) (by simp),
   w6 (q := 117654903) (l := 0) (by decide) (by decide) (by simp),
   w9 (q := 131795862) (l := 3913) (by decide) (by decide) (c111 (34623,3913) (by decide)),
   w12 (q := 146193853) (l := 0) (by decide) (by decide) (by simp),
   w15 (q := 160535243) (l := 0) (by decide) (by decide) (by simp),
   w17 (q := 174567997) (l := 89256) (by decide) (by decide) (c139 (245697,89256) (by decide)),
   w18 (q := 189216788) (l := 0) (by decide) (by decide) (by simp),
   w21 (q := 203959686) (l := 195332) (by decide) (by decide) (c150 (102261,195332) (by decide)),
   w21 (q := 216666525) (l := 936979) (by decide) (by decide) (c162 (164248,936979) (by decide)),
   later (q := 230757818) rank230605566 (by decide),
   w48 (q := 245059517) (l := 0) (by decide) (by decide) (by simp),
   w49 (q := 258656335) (l := 0) (by decide) (by decide) (by simp),
   w50 (q := 271910697) (l := 0) (by decide) (by decide) (by simp),
   w51 (q := 284773146) (l := 0) (by decide) (by decide) (by simp),
   w52 (q := 297210679) (l := 0) (by decide) (by decide) (by simp),
   w53 (q := 309188811) (l := 0) (by decide) (by decide) (by simp),
   w54 (q := 320677503) (l := 0) (by decide) (by decide) (by simp),
   later (q := 331635810) rank330342688 (by decide),
   later (q := 342505159) rank342505158 (by decide),
   later (q := 354277141) rank354277140 (by decide),
   later (q := 365648280) rank365648279 (by decide),
   later (q := 376611774) rank376611773 (by decide),
   later (q := 387169637) rank387169636 (by decide),
   later (q := 397326353) rank397326352 (by decide),
   later (q := 407074455) rank407074454 (by decide),
   later (q := 416426312) rank416426311 (by decide),
   later (q := 425382133) rank425382132 (by decide),
   later (q := 433951893) rank433951892 (by decide),
   later (q := 442136884) rank442136883 (by decide),
   later (q := 449957075) rank449957074 (by decide),
   later (q := 457419173) rank457419172 (by decide),
   later (q := 464532013) rank464532012 (by decide),
   later (q := 471306558) rank471306557 (by decide),
   later (q := 477756545) rank477756544 (by decide),
   later (q := 483887332) rank483887331 (by decide),
   later (q := 489716950) rank489716949 (by decide),
   later (q := 495253265) rank495253264 (by decide),
   later (q := 500510451) rank500510450 (by decide),
   later (q := 505498616) rank505498615 (by decide),
   later (q := 510218938) rank510218937 (by decide),
   later (q := 514690398) rank514690397 (by decide),
   later (q := 518919912) rank518919911 (by decide),
   later (q := 522929444) rank522929443 (by decide),
   later (q := 526723611) rank526723610 (by decide),
   later (q := 530314459) rank530314458 (by decide),
   later (q := 533714680) rank533714679 (by decide),
   later (q := 536927181) rank536927180 (by decide),
   later (q := 539968530) rank539968529 (by decide),
   later (q := 542842603) rank542842602 (by decide),
   later (q := 545554663) rank545554662 (by decide),
   w55 (q := 548112500) (l := 0) (by decide) (by decide) (by simp),
   w55 (q := 548393301) (l := 16823) (by decide) (by decide) (c256 (140400,16823) (by decide)),
   w55 (q := 548712938) (l := 36077) (by decide) (by decide) (c256 (300219,36077) (by decide)),
   w55 (q := 549078764) (l := 58011) (by decide) (by decide) (c256 (483132,58011) (by decide)),
   w55 (q := 549495510) (l := 83073) (by decide) (by decide) (c257 (167219,83073) (by decide)),
   w55 (q := 549971688) (l := 111727) (by decide) (by decide) (c257 (405308,111727) (by decide)),
   w55 (q := 550516114) (l := 144462) (by decide) (by decide) (c258 (153235,144462) (by decide)),
   w55 (q := 551138079) (l := 181957) (by decide) (by decide) (c258 (464217,181957) (by decide)),
   w55 (q := 551850484) (l := 224683) (by decide) (by decide) (c259 (296134,224683) (by decide)),
   w55 (q := 552662278) (l := 273478) (by decide) (by decide) (c260 (177745,273478) (by decide)),
   w55 (q := 553589383) (l := 329331) (by decide) (by decide) (c261 (117011,329331) (by decide)),
   w55 (q := 554650590) (l := 392925) (by decide) (by decide) (c262 (123329,392925) (by decide)),
   w55 (q := 555858876) (l := 465495) (by decide) (by decide) (c263 (203186,465495) (by decide)),
   w55 (q := 557237706) (l := 548355) (by decide) (by decide) (c264 (368315,548355) (by decide)),
   w55 (q := 558812046) (l := 642963) (by decide) (by decide) (c266 (106913,642963) (by decide)),
   w56 (q := 560609598) (l := 0) (by decide) (by decide) (by simp),
   w56 (q := 560783505) (l := 10524) (by decide) (by decide) (c267 (86953,10524) (by decide)),
   w56 (q := 560983461) (l := 22471) (by decide) (by decide) (c267 (186931,22471) (by decide)),
   w56 (q := 561210454) (l := 36070) (by decide) (by decide) (c267 (300428,36070) (by decide)),
   w56 (q := 561468835) (l := 51484) (by decide) (by decide) (c267 (429618,51484) (by decide)),
   w56 (q := 561761701) (l := 69123) (by decide) (by decide) (c268 (51765,69123) (by decide)),
   w56 (q := 562096842) (l := 89377) (by decide) (by decide) (c268 (219336,89377) (by decide)),
   w56 (q := 562481668) (l := 112491) (by decide) (by decide) (c268 (411749,112491) (by decide)),
   w56 (q := 562920834) (l := 138812) (by decide) (by decide) (c269 (107046,138812) (by decide)),
   w56 (q := 563420933) (l := 168860) (by decide) (by decide) (c269 (357095,168860) (by decide)),
   w56 (q := 563991845) (l := 203229) (by decide) (by decide) (c270 (118265,203229) (by decide)),
   w56 (q := 564644856) (l := 242309) (by decide) (by decide) (c270 (444771,242309) (by decide)),
   w56 (q := 565387376) (l := 287050) (by decide) (by decide) (c271 (291745,287050) (by decide)),
   w56 (q := 566237455) (l := 338157) (by decide) (by decide) (c272 (192498,338157) (by decide)),
   w56 (q := 567208488) (l := 396383) (by decide) (by decide) (c273 (153729,396383) (by decide)),
   w56 (q := 568314782) (l := 462897) (by decide) (by decide) (c274 (182590,462897) (by decide)),
   w57 (q := 569578548) (l := 0) (by decide) (by decide) (by simp),
   w57 (q := 569699103) (l := 7238) (by decide) (by decide) (c275 (60277,7238) (by decide)),
   w57 (q := 569836625) (l := 15455) (by decide) (by decide) (c275 (129038,15455) (by decide)),
   w57 (q := 569992748) (l := 24767) (by decide) (by decide) (c275 (207100,24767) (by decide)),
   w57 (q := 570169676) (l := 35415) (by decide) (by decide) (c275 (295564,35415) (by decide)),
   w57 (q := 570371988) (l := 47504) (by decide) (by decide) (c275 (396720,47504) (by decide)),
   w57 (q := 570601679) (l := 61323) (by decide) (by decide) (c275 (511565,61323) (by decide)),
   w57 (q := 570864240) (l := 77099) (by decide) (by decide) (c276 (118560,77099) (by decide)),
   w57 (q := 571163984) (l := 95158) (by decide) (by decide) (c276 (268432,95158) (by decide)),
   w57 (q := 571507105) (l := 115764) (by decide) (by decide) (c276 (439992,115764) (by decide)),
   w57 (q := 571898619) (l := 139267) (by decide) (by decide) (c277 (111463,139267) (by decide)),
   w57 (q := 572345176) (l := 166118) (by decide) (by decide) (c277 (334742,166118) (by decide)),
   w57 (q := 572855345) (l := 196849) (by decide) (by decide) (c278 (65540,196849) (by decide)),
   w57 (q := 573439234) (l := 232010) (by decide) (by decide) (c278 (357485,232010) (by decide)),
   w57 (q := 574107293) (l := 272117) (by decide) (by decide) (c279 (167228,272117) (by decide)),
   w57 (q := 574869326) (l := 317946) (by decide) (by decide) (c280 (23959,317946) (by decide)),
   later (q := 575740077) rank575012566 (by decide),
   w58 (q := 575904465) (l := 0) (by decide) (by decide) (by simp),
   w58 (q := 575995798) (l := 5481) (by decide) (by decide) (c281 (45667,5481) (by decide)),
   w58 (q := 576099937) (l := 11720) (by decide) (by decide) (c281 (97736,11720) (by decide)),
   w58 (q := 576218478) (l := 18811) (by decide) (by decide) (c281 (157007,18811) (by decide)),
   w58 (q := 576353207) (l := 26941) (by decide) (by decide) (c281 (224371,26941) (by decide)),
   w58 (q := 576507677) (l := 36225) (by decide) (by decide) (c281 (301606,36225) (by decide)),
   w58 (q := 576684073) (l := 46900) (by decide) (by decide) (c281 (389804,46900) (by decide)),
   w58 (q := 576886898) (l := 59120) (by decide) (by decide) (c281 (491217,59120) (by decide)),
   w58 (q := 577119078) (l := 73043) (by decide) (by decide) (c282 (83021,73043) (by decide)),
   w58 (q := 577383615) (l := 89029) (by decide) (by decide) (c282 (215289,89029) (by decide)),
   w58 (q := 577687349) (l := 107219) (by decide) (by decide) (c282 (367156,107219) (by decide)),
   w58 (q := 578032959) (l := 127918) (by decide) (by decide) (c283 (15675,127918) (by decide)),
   w58 (q := 578426240) (l := 151636) (by decide) (by decide) (c283 (212316,151636) (by decide)),
   w58 (q := 578876882) (l := 178630) (by decide) (by decide) (c283 (437637,178630) (by decide)),
   w58 (q := 579389768) (l := 209607) (by decide) (by decide) (c284 (169794,209607) (by decide)),
   later (q := 579978331) rank579640092 (by decide),
   w59 (q := 580263312) (l := 0) (by decide) (by decide) (by simp),
   w59 (q := 580325822) (l := 3824) (by decide) (by decide) (c285 (31255,3824) (by decide)),
   w59 (q := 580398478) (l := 8152) (by decide) (by decide) (c285 (67583,8152) (by decide)),
   w59 (q := 580480710) (l := 13099) (by decide) (by decide) (c285 (108699,13099) (by decide)),
   w59 (q := 580574703) (l := 18700) (by decide) (by decide) (c285 (155695,18700) (by decide)),
   w59 (q := 580681122) (l := 25164) (by decide) (by decide) (c285 (208905,25164) (by decide)),
   w59 (q := 580803938) (l := 32519) (by decide) (by decide) (c285 (270313,32519) (by decide)),
   w59 (q := 580943683) (l := 40930) (by decide) (by decide) (c285 (340185,40930) (by decide)),
   w59 (q := 581103492) (l := 50475) (by decide) (by decide) (c285 (420090,50475) (by decide)),
   w59 (q := 581284847) (l := 61368) (by decide) (by decide) (c285 (510767,61368) (by decide)),
   w59 (q := 581491814) (l := 73832) (by decide) (by decide) (c286 (89965,73832) (by decide)),
   w59 (q := 581728630) (l := 88137) (by decide) (by decide) (c286 (208373,88137) (by decide)),
   w59 (q := 582000425) (l := 104433) (by decide) (by decide) (c286 (344270,104433) (by decide)),
   w59 (q := 582310049) (l := 123059) (by decide) (by decide) (c286 (499082,123059) (by decide)),
   w59 (q := 582663943) (l := 144383) (by decide) (by decide) (c287 (151743,144383) (by decide)),
   later (q := 583069099) rank582868458 (by decide),
   w60 (q := 583303312) (l := 0) (by decide) (by decide) (by simp),
   w60 (q := 583343706) (l := 2468) (by decide) (by decide) (c288 (20197,2468) (by decide)),
   w60 (q := 583390598) (l := 5316) (by decide) (by decide) (c288 (43643,5316) (by decide)),
   w60 (q := 583444710) (l := 8568) (by decide) (by decide) (c288 (70699,8568) (by decide)),
   w60 (q := 583506498) (l := 12364) (by decide) (by decide) (c288 (101593,12364) (by decide)),
   w60 (q := 583578622) (l := 16712) (by decide) (by decide) (c288 (137655,16712) (by decide)),
   w60 (q := 583661234) (l := 21693) (by decide) (by decide) (c288 (178961,21693) (by decide)),
   w60 (q := 583755873) (l := 27369) (by decide) (by decide) (c288 (226280,27369) (by decide)),
   w60 (q := 583863717) (l := 33865) (by decide) (by decide) (c288 (280202,33865) (by decide)),
   w60 (q := 583987141) (l := 41293) (by decide) (by decide) (c288 (341914,41293) (by decide)),
   w60 (q := 584128273) (l := 49731) (by decide) (by decide) (c288 (412480,49731) (by decide)),
   w60 (q := 584288595) (l := 59328) (by decide) (by decide) (c288 (492641,59328) (by decide)),
   w60 (q := 584470938) (l := 70270) (by decide) (by decide) (c289 (59527,70270) (by decide)),
   w60 (q := 584678836) (l := 82802) (by decide) (by decide) (c289 (163476,82802) (by decide)),
   w60 (q := 584916944) (l := 97095) (by decide) (by decide) (c289 (282530,97095) (by decide)),
   later (q := 585188511) rank585127121 (by decide),
   w61 (q := 585427911) (l := 0) (by decide) (by decide) (by simp),
   w61 (q := 585458007) (l := 1823) (by decide) (by decide) (c290 (15048,1823) (by decide)),
   w61 (q := 585492644) (l := 3932) (by decide) (by decide) (c290 (32367,3932) (by decide)),
   w61 (q := 585532715) (l := 6352) (by decide) (by decide) (c290 (52402,6352) (by decide)),
   w61 (q := 585578695) (l := 9142) (by decide) (by decide) (c290 (75392,9142) (by decide)),
   w61 (q := 585631705) (l := 12322) (by decide) (by decide) (c290 (101897,12322) (by decide)),
   w61 (q := 585692125) (l := 15989) (by decide) (by decide) (c290 (132107,15989) (by decide)),
   w61 (q := 585761798) (l := 20183) (by decide) (by decide) (c290 (166944,20183) (by decide)),
   w61 (q := 585841484) (l := 24923) (by decide) (by decide) (c290 (206787,24923) (by decide)),
   w61 (q := 585931544) (l := 30317) (by decide) (by decide) (c290 (251817,30317) (by decide)),
   w61 (q := 586034030) (l := 36427) (by decide) (by decide) (c290 (303060,36427) (by decide)),
   w61 (q := 586150120) (l := 43357) (by decide) (by decide) (c290 (361105,43357) (by decide)),
   w61 (q := 586281790) (l := 51285) (by decide) (by decide) (c290 (426940,51285) (by decide)),
   w61 (q := 586432422) (l := 60332) (by decide) (by decide) (c290 (502256,60332) (by decide)),
   w61 (q := 586604315) (l := 70738) (by decide) (by decide) (c291 (63916,70738) (by decide)),
   later (q := 586802029) rank586683221 (by decide),
   w62 (q := 586892640) (l := 0) (by decide) (by decide) (by simp),
   w62 (q := 586911792) (l := 1157) (by decide) (by decide) (c292 (9576,1157) (by decide)),
   w62 (q := 586933775) (l := 2491) (by decide) (by decide) (c292 (20567,2491) (by decide)),
   w62 (q := 586959121) (l := 3993) (by decide) (by decide) (c292 (33240,3993) (by decide)),
   w62 (q := 586987659) (l := 5663) (by decide) (by decide) (c292 (47509,5663) (by decide)),
   w62 (q := 587019389) (l := 7588) (by decide) (by decide) (c292 (63374,7588) (by decide)),
   w62 (q := 587055964) (l := 9810) (by decide) (by decide) (c292 (81662,9810) (by decide)),
   w62 (q := 587098182) (l := 12352) (by decide) (by decide) (c292 (102771,12352) (by decide)),
   w62 (q := 587146480) (l := 15255) (by decide) (by decide) (c292 (126920,15255) (by decide)),
   w62 (q := 587201637) (l := 18565) (by decide) (by decide) (c292 (154498,18565) (by decide)),
   w62 (q := 587264527) (l := 22343) (by decide) (by decide) (c292 (185943,22343) (by decide)),
   w62 (q := 587336309) (l := 26667) (by decide) (by decide) (c292 (221834,26667) (by decide)),
   w62 (q := 587418465) (l := 31658) (by decide) (by decide) (c292 (262912,31658) (by decide)),
   w62 (q := 587513294) (l := 37361) (by decide) (by decide) (c292 (310327,37361) (by decide)),
   w62 (q := 587621651) (l := 43870) (by decide) (by decide) (c292 (364505,43870) (by decide)),
   w62 (q := 587745322) (l := 51308) (by decide) (by decide) (c292 (426341,51308) (by decide)),
   later (q := 587886644) rank587763865 (by decide),
   w63 (q := 587907943) (l := 0) (by decide) (by decide) (by simp),
   w63 (q := 587923561) (l := 947) (by decide) (by decide) (c293 (7809,947) (by decide)),
   w63 (q := 587941554) (l := 1992) (by decide) (by decide) (c293 (16806,1992) (by decide)),
   w63 (q := 587961409) (l := 3212) (by decide) (by decide) (c293 (26733,3212) (by decide)),
   w63 (q := 587984589) (l := 4608) (by decide) (by decide) (c293 (38323,4608) (by decide)),
   w63 (q := 588011113) (l := 6204) (by decide) (by decide) (c293 (51585,6204) (by decide)),
   w63 (q := 588041437) (l := 7954) (by decide) (by decide) (c293 (66747,7954) (by decide)),
   w63 (q := 588074687) (l := 9984) (by decide) (by decide) (c293 (83372,9984) (by decide)),
   w63 (q := 588113257) (l := 12263) (by decide) (by decide) (c293 (102657,12263) (by decide)),
   w63 (q := 588156558) (l := 14905) (by decide) (by decide) (c293 (124308,14905) (by decide)),
   w63 (q := 588206756) (l := 17900) (by decide) (by decide) (c293 (149407,17900) (by decide)),
   w63 (q := 588263661) (l := 21314) (by decide) (by decide) (c293 (177859,21314) (by decide)),
   w63 (q := 588328527) (l := 25224) (by decide) (by decide) (c293 (210292,25224) (by decide)),
   w63 (q := 588402817) (l := 29659) (by decide) (by decide) (c293 (247437,29659) (by decide)),
   w63 (q := 588487082) (l := 34744) (by decide) (by decide) (c293 (289570,34744) (by decide)),
   later (q := 588583697) rank588505207 (by decide),
   w64 (q := 588604255) (l := 0) (by decide) (by decide) (by simp),
   w64 (q := 588613622) (l := 541) (by decide) (by decide) (c294 (4684,541) (by decide)),
   w64 (q := 588623901) (l := 1145) (by decide) (by decide) (c294 (9823,1145) (by decide)),
   w64 (q := 588635377) (l := 1833) (by decide) (by decide) (c294 (15561,1833) (by decide)),
   w64 (q := 588648449) (l := 2625) (by decide) (by decide) (c294 (22097,2625) (by decide)),
   w64 (q := 588663497) (l := 3492) (by decide) (by decide) (c294 (29621,3492) (by decide)),
   w64 (q := 588679970) (l := 4492) (by decide) (by decide) (c294 (37858,4492) (by decide)),
   w64 (q := 588698970) (l := 5637) (by decide) (by decide) (c294 (47358,5637) (by decide)),
   w64 (q := 588720725) (l := 6954) (by decide) (by decide) (c294 (58235,6954) (by decide)),
   w64 (q := 588745748) (l := 8436) (by decide) (by decide) (c294 (70747,8436) (by decide)),
   w64 (q := 588773906) (l := 10162) (by decide) (by decide) (c294 (84826,10162) (by decide)),
   w64 (q := 588806700) (l := 12172) (by decide) (by decide) (c294 (101223,12172) (by decide)),
   w64 (q := 588844890) (l := 14461) (by decide) (by decide) (c294 (120318,14461) (by decide)),
   w64 (q := 588888381) (l := 17096) (by decide) (by decide) (c294 (142063,17096) (by decide)),
   w64 (q := 588938446) (l := 20123) (by decide) (by decide) (c294 (167096,20123) (by decide)),
   w64 (q := 588995959) (l := 23616) (by decide) (by decide) (c294 (195852,23616) (by decide)),
   later (q := 589062326) rank589008973 (by decide),
   w65 (q := 589077887) (l := 0) (by decide) (by decide) (by simp),
   w65 (q := 589085107) (l := 425) (by decide) (by decide) (c295 (3610,425) (by decide)),
   w65 (q := 589093182) (l := 905) (by decide) (by decide) (c295 (7648,905) (by decide)),
   w65 (q := 589102302) (l := 1458) (by decide) (by decide) (c295 (12208,1458) (by decide)),
   w65 (q := 589112809) (l := 2082) (by decide) (by decide) (c295 (17461,2082) (by decide)),
   w65 (q := 589124665) (l := 2794) (by decide) (by decide) (c295 (23389,2794) (by decide)),
   w65 (q := 589138193) (l := 3603) (by decide) (by decide) (c295 (30153,3603) (by decide)),
   w65 (q := 589153564) (l := 4525) (by decide) (by decide) (c295 (37839,4525) (by decide)),
   w65 (q := 589171082) (l := 5587) (by decide) (by decide) (c295 (46598,5587) (by decide)),
   w65 (q := 589191260) (l := 6822) (by decide) (by decide) (c295 (56687,6822) (by decide)),
   w65 (q := 589214725) (l := 8248) (by decide) (by decide) (c295 (68419,8248) (by decide)),
   w65 (q := 589241819) (l := 9847) (by decide) (by decide) (c295 (81966,9847) (by decide)),
   w65 (q := 589272200) (l := 11681) (by decide) (by decide) (c295 (97157,11681) (by decide)),
   w65 (q := 589307046) (l := 13776) (by decide) (by decide) (c295 (114580,13776) (by decide)),
   w65 (q := 589346851) (l := 16136) (by decide) (by decide) (c295 (134482,16136) (by decide)),
   later (q := 589391691) rank589370733 (by decide),
   w66 (q := 589419260) (l := 0) (by decide) (by decide) (by simp),
   w66 (q := 589424409) (l := 301) (by decide) (by decide) (c296 (2574,301) (by decide)),
   w66 (q := 589430128) (l := 637) (by decide) (by decide) (c296 (5434,637) (by decide)),
   w66 (q := 589436512) (l := 1013) (by decide) (by decide) (c296 (8626,1013) (by decide)),
   w66 (q := 589443656) (l := 1457) (by decide) (by decide) (c296 (12198,1457) (by decide)),
   w66 (q := 589452092) (l := 1975) (by decide) (by decide) (c296 (16416,1975) (by decide)),
   w66 (q := 589461934) (l := 2574) (by decide) (by decide) (c296 (21337,2574) (by decide)),
   w66 (q := 589473315) (l := 3267) (by decide) (by decide) (c296 (27027,3267) (by decide)),
   w66 (q := 589486482) (l := 4055) (by decide) (by decide) (c296 (33611,4055) (by decide)),
   w66 (q := 589501454) (l := 4925) (by decide) (by decide) (c296 (41097,4925) (by decide)),
   w66 (q := 589517984) (l := 5931) (by decide) (by decide) (c296 (49362,5931) (by decide)),
   w66 (q := 589537098) (l := 7043) (by decide) (by decide) (c296 (58919,7043) (by decide)),
   w66 (q := 589558226) (l := 8340) (by decide) (by decide) (c296 (69483,8340) (by decide)),
   w66 (q := 589582869) (l := 9806) (by decide) (by decide) (c296 (81804,9806) (by decide)),
   w66 (q := 589610723) (l := 11482) (by decide) (by decide) (c296 (95731,11482) (by decide)),
   later (q := 589642567) rank589625029 (by decide),
   w67 (q := 589658793) (l := 0) (by decide) (by decide) (by simp),
   w67 (q := 589662042) (l := 198) (by decide) (by decide) (c297 (1625,198) (by decide)),
   w67 (q := 589665804) (l := 412) (by decide) (by decide) (c297 (3506,412) (by decide)),
   w67 (q := 589669870) (l := 682) (by decide) (by decide) (c297 (5539,682) (by decide)),
   w67 (q := 589675000) (l := 998) (by decide) (by decide) (c297 (8104,998) (by decide)),
   w67 (q := 589681004) (l := 1354) (by decide) (by decide) (c297 (11106,1354) (by decide)),
   w67 (q := 589687768) (l := 1749) (by decide) (by decide) (c297 (14488,1749) (by decide)),
   w67 (q := 589695273) (l := 2181) (by decide) (by decide) (c297 (18240,2181) (by decide)),
   w67 (q := 589703481) (l := 2702) (by decide) (by decide) (c297 (22344,2702) (by decide)),
   w67 (q := 589713380) (l := 3285) (by decide) (by decide) (c297 (27294,3285) (by decide)),
   w67 (q := 589724457) (l := 3967) (by decide) (by decide) (c297 (32832,3967) (by decide)),
   w67 (q := 589737415) (l := 4717) (by decide) (by decide) (c297 (39311,4717) (by decide)),
   w67 (q := 589751665) (l := 5584) (by decide) (by decide) (c297 (46436,5584) (by decide)),
   w67 (q := 589768138) (l := 6601) (by decide) (by decide) (c297 (54673,6601) (by decide)),
   w67 (q := 589787461) (l := 7733) (by decide) (by decide) (c297 (64334,7733) (by decide)),
   later (q := 589808969) rank589801406 (by decide),
   w68 (q := 589825119) (l := 0) (by decide) (by decide) (by simp),
   w68 (q := 589826430) (l := 79) (by decide) (by decide) (c298 (656,79) (by decide)),
   w68 (q := 589827931) (l := 167) (by decide) (by decide) (c298 (1406,167) (by decide)),
   w68 (q := 589829603) (l := 276) (by decide) (by decide) (c298 (2242,276) (by decide)),
   w68 (q := 589831674) (l := 391) (by decide) (by decide) (c298 (3278,391) (by decide)),
   w68 (q := 589833859) (l := 532) (by decide) (by decide) (c298 (4370,532) (by decide)),
   w68 (q := 589836538) (l := 700) (by decide) (by decide) (c298 (5710,700) (by decide)),
   w68 (q := 589839730) (l := 909) (by decide) (by decide) (c298 (7306,909) (by decide)),
   w68 (q := 589843701) (l := 1157) (by decide) (by decide) (c298 (9291,1157) (by decide)),
   w68 (q := 589848413) (l := 1429) (by decide) (by decide) (c298 (11647,1429) (by decide)),
   w68 (q := 589853581) (l := 1749) (by decide) (by decide) (c298 (14231,1749) (by decide)),
   w68 (q := 589859661) (l := 2134) (by decide) (by decide) (c298 (17271,2134) (by decide)),
   w68 (q := 589866976) (l := 2576) (by decide) (by decide) (c298 (20929,2576) (by decide)),
   w68 (q := 589875374) (l := 3115) (by decide) (by decide) (c298 (25128,3115) (by decide)),
   w68 (q := 589885615) (l := 3709) (by decide) (by decide) (c298 (30248,3709) (by decide)),
   w68 (q := 589896901) (l := 4374) (by decide) (by decide) (c298 (35891,4374) (by decide)),
   w68 (q := 589909536) (l := 5153) (by decide) (by decide) (c298 (42209,5153) (by decide)),
   w68 (q := 589924337) (l := 6042) (by decide) (by decide) (c298 (49609,6042) (by decide)),
   later (q := 589941228) rank589929637 (by decide),
   w69 (q := 589947213) (l := 0) (by decide) (by decide) (by simp),
   w69 (q := 589949341) (l := 124) (by decide) (by decide) (c299 (1064,124) (by decide)),
   w69 (q := 589951697) (l := 270) (by decide) (by decide) (c299 (2242,270) (by decide)),
   w69 (q := 589954471) (l := 442) (by decide) (by decide) (c299 (3629,442) (by decide)),
   w69 (q := 589957739) (l := 638) (by decide) (by decide) (c299 (5263,638) (by decide)),
   w69 (q := 589961463) (l := 848) (by decide) (by decide) (c299 (7125,848) (by decide)),
   w69 (q := 589965453) (l := 1080) (by decide) (by decide) (c299 (9120,1080) (by decide)),
   w69 (q := 589969861) (l := 1348) (by decide) (by decide) (c299 (11324,1348) (by decide)),
   w69 (q := 589974953) (l := 1664) (by decide) (by decide) (c299 (13870,1664) (by decide)),
   w69 (q := 589980957) (l := 2025) (by decide) (by decide) (c299 (16872,2025) (by decide)),
   w69 (q := 589987816) (l := 2443) (by decide) (by decide) (c299 (20302,2443) (by decide)),
   w69 (q := 589995758) (l := 2914) (by decide) (by decide) (c299 (24273,2914) (by decide)),
   w69 (q := 590004707) (l := 3468) (by decide) (by decide) (c299 (28747,3468) (by decide)),
   w69 (q := 590015233) (l := 4109) (by decide) (by decide) (c299 (34010,4109) (by decide)),
   later (q := 590027412) rank590022737 (by decide),
   w70 (q := 590035506) (l := 0) (by decide) (by decide) (by simp),
   w70 (q := 590036589) (l := 67) (by decide) (by decide) (c300 (541,67) (by decide)),
   w70 (q := 590037862) (l := 133) (by decide) (by decide) (c300 (1178,133) (by decide)),
   w70 (q := 590039116) (l := 199) (by decide) (by decide) (c300 (1805,199) (by decide)),
   w70 (q := 590040370) (l := 288) (by decide) (by decide) (c300 (2432,288) (by decide)),
   w70 (q := 590042061) (l := 386) (by decide) (by decide) (c300 (3277,386) (by decide)),
   w70 (q := 590043923) (l := 493) (by decide) (by decide) (c300 (4208,493) (by decide)),
   w70 (q := 590045956) (l := 621) (by decide) (by decide) (c300 (5225,621) (by decide)),
   w70 (q := 590048388) (l := 753) (by decide) (by decide) (c300 (6441,753) (by decide)),
   w70 (q := 590050896) (l := 913) (by decide) (by decide) (c300 (7695,913) (by decide)),
   w70 (q := 590053936) (l := 1091) (by decide) (by decide) (c300 (9215,1091) (by decide)),
   w70 (q := 590057318) (l := 1304) (by decide) (by decide) (c300 (10906,1304) (by decide)),
   w70 (q := 590061365) (l := 1550) (by decide) (by decide) (c300 (12929,1550) (by decide)),
   w70 (q := 590066039) (l := 1840) (by decide) (by decide) (c300 (15266,1840) (by decide)),
   w70 (q := 590071549) (l := 2166) (by decide) (by decide) (c300 (18021,2166) (by decide)),
   w70 (q := 590077743) (l := 2549) (by decide) (by decide) (c300 (21118,2549) (by decide)),
   w70 (q := 590085020) (l := 2998) (by decide) (by decide) (c300 (24757,2998) (by decide)),
   later (q := 590093551) rank590088059 (by decide),
   w71 (q := 590097009) (l := 0) (by decide) (by decide) (by simp),
   w71 (q := 590097256) (l := 15) (by decide) (by decide) (c301 (124,15) (by decide)),
   w71 (q := 590097541) (l := 30) (by decide) (by decide) (c301 (266,30) (by decide)),
   w71 (q := 590097826) (l := 47) (by decide) (by decide) (c301 (409,47) (by decide)),
   w71 (q := 590098149) (l := 67) (by decide) (by decide) (c301 (570,67) (by decide)),
   w71 (q := 590098529) (l := 83) (by decide) (by decide) (c301 (760,83) (by decide)),
   w71 (q := 590098833) (l := 101) (by decide) (by decide) (c301 (912,101) (by decide)),
   w71 (q := 590099175) (l := 123) (by decide) (by decide) (c301 (1083,123) (by decide)),
   w71 (q := 590099593) (l := 157) (by decide) (by decide) (c301 (1292,157) (by decide)),
   w71 (q := 590100239) (l := 189) (by decide) (by decide) (c301 (1615,189) (by decide)),
   w71 (q := 590100847) (l := 221) (by decide) (by decide) (c301 (1919,221) (by decide)),
   w71 (q := 590101455) (l := 265) (by decide) (by decide) (c301 (2223,265) (by decide)),
   w71 (q := 590102291) (l := 308) (by decide) (by decide) (c301 (2641,308) (by decide)),
   w71 (q := 590103108) (l := 345) (by decide) (by decide) (c301 (3050,345) (by decide)),
   w71 (q := 590103811) (l := 390) (by decide) (by decide) (c301 (3401,390) (by decide)),
   w71 (q := 590104666) (l := 434) (by decide) (by decide) (c301 (3829,434) (by decide)),
   w71 (q := 590105502) (l := 479) (by decide) (by decide) (c301 (4247,479) (by decide)),
   w71 (q := 590106357) (l := 526) (by decide) (by decide) (c301 (4674,526) (by decide)),
   w71 (q := 590107250) (l := 573) (by decide) (by decide) (c301 (5121,573) (by decide)),
   w71 (q := 590108143) (l := 630) (by decide) (by decide) (c301 (5567,630) (by decide)),
   w71 (q := 590109226) (l := 692) (by decide) (by decide) (c301 (6109,692) (by decide)),
   w71 (q := 590110404) (l := 769) (by decide) (by decide) (c301 (6698,769) (by decide)),
   w71 (q := 590111867) (l := 854) (by decide) (by decide) (c301 (7429,854) (by decide)),
   w71 (q := 590113482) (l := 948) (by decide) (by decide) (c301 (8237,948) (by decide)),
   w71 (q := 590115268) (l := 1059) (by decide) (by decide) (c301 (9130,1059) (by decide)),
   w71 (q := 590117377) (l := 1184) (by decide) (by decide) (c301 (10184,1184) (by decide)),
   w71 (q := 590119752) (l := 1342) (by decide) (by decide) (c301 (11372,1342) (by decide)),
   w71 (q := 590122754) (l := 1508) (by decide) (by decide) (c301 (12873,1508) (by decide)),
   w71 (q := 590125908) (l := 1697) (by decide) (by decide) (c301 (14450,1697) (by decide)),
   w71 (q := 590129499) (l := 1912) (by decide) (by decide) (c301 (16245,1912) (by decide)),
   w71 (q := 590133584) (l := 2166) (by decide) (by decide) (c301 (18288,2166) (by decide)),
   w71 (q := 590138410) (l := 2461) (by decide) (by decide) (c301 (20701,2461) (by decide)),
   later (q := 590144015) rank590138751 (by decide),
   w72 (q := 590144300) (l := 0) (by decide) (by decide) (by simp),
   w72 (q := 590144433) (l := 9) (by decide) (by decide) (c302 (66,9) (by decide)),
   w72 (q := 590144604) (l := 21) (by decide) (by decide) (c302 (152,21) (by decide)),
   w72 (q := 590144832) (l := 33) (by decide) (by decide) (c302 (266,33) (by decide)),
   w72 (q := 590145060) (l := 50) (by decide) (by decide) (c302 (380,50) (by decide)),
   w72 (q := 590145383) (l := 68) (by decide) (by decide) (c302 (541,68) (by decide)),
   w72 (q := 590145725) (l := 88) (by decide) (by decide) (c302 (712,88) (by decide)),
   w72 (q := 590146105) (l := 110) (by decide) (by decide) (c302 (902,110) (by decide)),
   w72 (q := 590146523) (l := 127) (by decide) (by decide) (c302 (1111,127) (by decide)),
   w72 (q := 590146846) (l := 142) (by decide) (by decide) (c302 (1273,142) (by decide)),
   w72 (q := 590147131) (l := 163) (by decide) (by decide) (c302 (1415,163) (by decide)),
   w72 (q := 590147530) (l := 184) (by decide) (by decide) (c302 (1615,184) (by decide)),
   w72 (q := 590147929) (l := 211) (by decide) (by decide) (c302 (1814,211) (by decide)),
   w72 (q := 590148442) (l := 238) (by decide) (by decide) (c302 (2071,238) (by decide)),
   w72 (q := 590148955) (l := 271) (by decide) (by decide) (c302 (2327,271) (by decide)),
   w72 (q := 590149582) (l := 306) (by decide) (by decide) (c302 (2641,306) (by decide)),
   w72 (q := 590150247) (l := 347) (by decide) (by decide) (c302 (2973,347) (by decide)),
   w72 (q := 590151026) (l := 394) (by decide) (by decide) (c302 (3363,394) (by decide)),
   w72 (q := 590151919) (l := 455) (by decide) (by decide) (c302 (3809,455) (by decide)),
   w72 (q := 590153078) (l := 521) (by decide) (by decide) (c302 (4389,521) (by decide)),
   w72 (q := 590154332) (l := 595) (by decide) (by decide) (c302 (5016,595) (by decide)),
   w72 (q := 590155738) (l := 684) (by decide) (by decide) (c302 (5719,684) (by decide)),
   w72 (q := 590157429) (l := 776) (by decide) (by decide) (c302 (6564,776) (by decide)),
   w72 (q := 590159177) (l := 889) (by decide) (by decide) (c302 (7438,889) (by decide)),
   w72 (q := 590161324) (l := 1031) (by decide) (by decide) (c302 (8512,1031) (by decide)),
   w72 (q := 590164022) (l := 1191) (by decide) (by decide) (c302 (9861,1191) (by decide)),
   w72 (q := 590167062) (l := 1367) (by decide) (by decide) (c302 (11381,1367) (by decide)),
   w72 (q := 590170406) (l := 1563) (by decide) (by decide) (c302 (13053,1563) (by decide)),
   later (q := 590174130) rank590171127 (by decide),
   w73 (q := 590174852) (l := 0) (by decide) (by decide) (by simp),
   w73 (q := 590175080) (l := 16) (by decide) (by decide) (c303 (114,16) (by decide)),
   w73 (q := 590175384) (l := 38) (by decide) (by decide) (c303 (266,38) (by decide)),
   w73 (q := 590175802) (l := 65) (by decide) (by decide) (c303 (475,65) (by decide)),
   w73 (q := 590176315) (l := 95) (by decide) (by decide) (c303 (731,95) (by decide)),
   w73 (q := 590176885) (l := 128) (by decide) (by decide) (c303 (1016,128) (by decide)),
   w73 (q := 590177512) (l := 159) (by decide) (by decide) (c303 (1330,159) (by decide)),
   w73 (q := 590178101) (l := 193) (by decide) (by decide) (c303 (1624,193) (by decide)),
   w73 (q := 590178747) (l := 235) (by decide) (by decide) (c303 (1947,235) (by decide)),
   w73 (q := 590179545) (l := 279) (by decide) (by decide) (c303 (2346,279) (by decide)),
   w73 (q := 590180381) (l := 334) (by decide) (by decide) (c303 (2764,334) (by decide)),
   w73 (q := 590181426) (l := 388) (by decide) (by decide) (c303 (3287,388) (by decide)),
   w73 (q := 590182452) (l := 449) (by decide) (by decide) (c303 (3800,449) (by decide)),
   w73 (q := 590183611) (l := 526) (by decide) (by decide) (c303 (4379,526) (by decide)),
   w73 (q := 590185074) (l := 614) (by decide) (by decide) (c303 (5111,614) (by decide)),
   w73 (q := 590186746) (l := 713) (by decide) (by decide) (c303 (5947,713) (by decide)),
   w73 (q := 590188627) (l := 827) (by decide) (by decide) (c303 (6887,827) (by decide)),
   later (q := 590190793) rank590190260 (by decide),
   w74 (q := 590192940) (l := 0) (by decide) (by decide) (by simp),
   w74 (q := 590193301) (l := 25) (by decide) (by decide) (c304 (180,25) (by decide)),
   w74 (q := 590193776) (l := 54) (by decide) (by decide) (c304 (418,54) (by decide)),
   w74 (q := 590194327) (l := 87) (by decide) (by decide) (c304 (693,87) (by decide)),
   w74 (q := 590194954) (l := 130) (by decide) (by decide) (c304 (1007,130) (by decide)),
   w74 (q := 590195771) (l := 173) (by decide) (by decide) (c304 (1415,173) (by decide)),
   w74 (q := 590196588) (l := 213) (by decide) (by decide) (c304 (1824,213) (by decide)),
   w74 (q := 590197348) (l := 260) (by decide) (by decide) (c304 (2204,260) (by decide)),
   w74 (q := 590198241) (l := 317) (by decide) (by decide) (c304 (2650,317) (by decide)),
   w74 (q := 590199324) (l := 377) (by decide) (by decide) (c304 (3192,377) (by decide)),
   w74 (q := 590200464) (l := 445) (by decide) (by decide) (c304 (3762,445) (by decide)),
   w74 (q := 590201756) (l := 526) (by decide) (by decide) (c304 (4408,526) (by decide)),
   later (q := 590203295) rank590203085 (by decide),
   w75 (q := 590204872) (l := 0) (by decide) (by decide) (by simp),
   w75 (q := 590205176) (l := 21) (by decide) (by decide) (c305 (152,21) (by decide)),
   w75 (q := 590205575) (l := 44) (by decide) (by decide) (c305 (351,44) (by decide)),
   w75 (q := 590206012) (l := 71) (by decide) (by decide) (c305 (570,71) (by decide)),
   w75 (q := 590206525) (l := 101) (by decide) (by decide) (c305 (826,101) (by decide)),
   w75 (q := 590207095) (l := 136) (by decide) (by decide) (c305 (1111,136) (by decide)),
   w75 (q := 590207760) (l := 177) (by decide) (by decide) (c305 (1444,177) (by decide)),
   w75 (q := 590208539) (l := 222) (by decide) (by decide) (c305 (1833,222) (by decide)),
   w75 (q := 590209394) (l := 278) (by decide) (by decide) (c305 (2261,278) (by decide)),
   w75 (q := 590210458) (l := 346) (by decide) (by decide) (c305 (2793,346) (by decide)),
   w75 (q := 590211750) (l := 419) (by decide) (by decide) (c305 (3439,419) (by decide)),
   w75 (q := 590213137) (l := 497) (by decide) (by decide) (c305 (4132,497) (by decide)),
   later (q := 590214619) rank590213383 (by decide),
   w76 (q := 590214847) (l := 0) (by decide) (by decide) (by simp),
   w76 (q := 590214961) (l := 11) (by decide) (by decide) (c306 (57,11) (by decide)),
   w76 (q := 590215170) (l := 31) (by decide) (by decide) (c306 (162,31) (by decide)),
   w76 (q := 590215550) (l := 56) (by decide) (by decide) (c306 (352,56) (by decide)),
   w76 (q := 590216025) (l := 87) (by decide) (by decide) (c306 (589,87) (by decide)),
   w76 (q := 590216614) (l := 125) (by decide) (by decide) (c306 (884,125) (by decide)),
   w76 (q := 590217336) (l := 161) (by decide) (by decide) (c306 (1245,161) (by decide)),
   w76 (q := 590218020) (l := 209) (by decide) (by decide) (c306 (1587,209) (by decide)),
   w76 (q := 590218932) (l := 272) (by decide) (by decide) (c306 (2043,272) (by decide)),
   w76 (q := 590220129) (l := 339) (by decide) (by decide) (c306 (2641,339) (by decide)),
   later (q := 590221402) rank590220584 (by decide),
   w77 (q := 590221934) (l := 0) (by decide) (by decide) (by simp),
   w77 (q := 590221991) (l := 4) (by decide) (by decide) (c307 (28,4) (by decide)),
   w77 (q := 590222067) (l := 9) (by decide) (by decide) (c307 (66,9) (by decide)),
   w77 (q := 590222162) (l := 16) (by decide) (by decide) (c307 (114,16) (by decide)),
   w77 (q := 590222295) (l := 22) (by decide) (by decide) (c307 (180,22) (by decide)),
   w77 (q := 590222409) (l := 32) (by decide) (by decide) (c307 (237,32) (by decide)),
   w77 (q := 590222599) (l := 46) (by decide) (by decide) (c307 (332,46) (by decide)),
   w77 (q := 590222865) (l := 60) (by decide) (by decide) (c307 (465,60) (by decide)),
   w77 (q := 590223131) (l := 75) (by decide) (by decide) (c307 (598,75) (by decide)),
   w77 (q := 590223416) (l := 91) (by decide) (by decide) (c307 (741,91) (by decide)),
   w77 (q := 590223720) (l := 104) (by decide) (by decide) (c307 (893,104) (by decide)),
   w77 (q := 590223967) (l := 115) (by decide) (by decide) (c307 (1016,115) (by decide)),
   w77 (q := 590224176) (l := 128) (by decide) (by decide) (c307 (1121,128) (by decide)),
   w77 (q := 590224423) (l := 139) (by decide) (by decide) (c307 (1244,139) (by decide)),
   w77 (q := 590224632) (l := 150) (by decide) (by decide) (c307 (1349,150) (by decide)),
   w77 (q := 590224841) (l := 159) (by decide) (by decide) (c307 (1453,159) (by decide)),
   w77 (q := 590225012) (l := 172) (by decide) (by decide) (c307 (1539,172) (by decide)),
   w77 (q := 590225259) (l := 189) (by decide) (by decide) (c307 (1662,189) (by decide)),
   w77 (q := 590225582) (l := 207) (by decide) (by decide) (c307 (1824,207) (by decide)),
   w77 (q := 590225924) (l := 230) (by decide) (by decide) (c307 (1995,230) (by decide)),
   w77 (q := 590226361) (l := 257) (by decide) (by decide) (c307 (2213,257) (by decide)),
   w77 (q := 590226874) (l := 292) (by decide) (by decide) (c307 (2470,292) (by decide)),
   w77 (q := 590227539) (l := 328) (by decide) (by decide) (c307 (2802,328) (by decide)),
   later (q := 590228223) rank590227690 (by decide),
   w78 (q := 590228413) (l := 0) (by decide) (by decide) (by simp),
   w78 (q := 590228584) (l := 9) (by decide) (by decide) (c308 (86,9) (by decide)),
   w78 (q := 590228755) (l := 17) (by decide) (by decide) (c308 (171,17) (by decide)),
   w78 (q := 590228907) (l := 27) (by decide) (by decide) (c308 (247,27) (by decide)),
   w78 (q := 590229097) (l := 41) (by decide) (by decide) (c308 (342,41) (by decide)),
   w78 (q := 590229363) (l := 56) (by decide) (by decide) (c308 (475,56) (by decide)),
   w78 (q := 590229648) (l := 73) (by decide) (by decide) (c308 (618,73) (by decide)),
   w78 (q := 590229971) (l := 90) (by decide) (by decide) (c308 (779,90) (by decide)),
   w78 (q := 590230294) (l := 103) (by decide) (by decide) (c308 (941,103) (by decide)),
   w78 (q := 590230541) (l := 119) (by decide) (by decide) (c308 (1064,119) (by decide)),
   w78 (q := 590230845) (l := 136) (by decide) (by decide) (c308 (1216,136) (by decide)),
   w78 (q := 590231168) (l := 155) (by decide) (by decide) (c308 (1378,155) (by decide)),
   w78 (q := 590231529) (l := 175) (by decide) (by decide) (c308 (1558,175) (by decide)),
   later (q := 590231909) rank590231642 (by decide),
   w79 (q := 590232004) (l := 0) (by decide) (by decide) (by simp),
   w79 (q := 590232080) (l := 6) (by decide) (by decide) (c309 (38,6) (by decide)),
   w79 (q := 590232194) (l := 14) (by decide) (by decide) (c309 (95,14) (by decide)),
   w79 (q := 590232346) (l := 23) (by decide) (by decide) (c309 (171,23) (by decide)),
   w79 (q := 590232517) (l := 29) (by decide) (by decide) (c309 (256,29) (by decide)),
   w79 (q := 590232631) (l := 36) (by decide) (by decide) (c309 (313,36) (by decide)),
   w79 (q := 590232764) (l := 44) (by decide) (by decide) (c309 (380,44) (by decide)),
   w79 (q := 590232916) (l := 52) (by decide) (by decide) (c309 (456,52) (by decide)),
   w79 (q := 590233068) (l := 62) (by decide) (by decide) (c309 (532,62) (by decide)),
   w79 (q := 590233258) (l := 74) (by decide) (by decide) (c309 (627,74) (by decide)),
   w79 (q := 590233486) (l := 87) (by decide) (by decide) (c309 (741,87) (by decide)),
   later (q := 590233733) rank590233694 (by decide),
   w80 (q := 590233961) (l := 0) (by decide) (by decide) (by simp),
   w80 (q := 590234037) (l := 2) (by decide) (by decide) (c310 (38,2) (by decide)),
   w80 (q := 590234075) (l := 3) (by decide) (by decide) (c310 (57,3) (by decide)),
   w80 (q := 590234094) (l := 5) (by decide) (by decide) (c310 (67,5) (by decide)),
   w80 (q := 590234132) (l := 6) (by decide) (by decide) (c310 (86,6) (by decide)),
   w80 (q := 590234151) (l := 7) (by decide) (by decide) (c310 (95,7) (by decide)),
   w80 (q := 590234170) (l := 9) (by decide) (by decide) (c310 (105,9) (by decide)),
   w80 (q := 590234208) (l := 13) (by decide) (by decide) (c310 (124,13) (by decide)),
   w80 (q := 590234284) (l := 16) (by decide) (by decide) (c310 (162,16) (by decide)),
   w80 (q := 590234341) (l := 20) (by decide) (by decide) (c310 (190,20) (by decide)),
   w80 (q := 590234417) (l := 23) (by decide) (by decide) (c310 (228,23) (by decide)),
   w80 (q := 590234474) (l := 29) (by decide) (by decide) (c310 (257,29) (by decide)),
   w80 (q := 590234588) (l := 37) (by decide) (by decide) (c310 (314,37) (by decide)),
   w80 (q := 590234740) (l := 45) (by decide) (by decide) (c310 (390,45) (by decide)),
   w80 (q := 590234892) (l := 56) (by decide) (by decide) (c310 (466,56) (by decide)),
   w80 (q := 590235101) (l := 73) (by decide) (by decide) (c310 (570,73) (by decide)),
   w81 (q := 590235424) (l := 0) (by decide) (by decide) (by simp),
   w81 (q := 590235519) (l := 8) (by decide) (by decide) (c311 (47,8) (by decide)),
   w81 (q := 590235671) (l := 16) (by decide) (by decide) (c311 (123,16) (by decide)),
   w81 (q := 590235823) (l := 24) (by decide) (by decide) (c311 (199,24) (by decide)),
   w81 (q := 590235975) (l := 33) (by decide) (by decide) (c311 (275,33) (by decide)),
   w81 (q := 590236146) (l := 39) (by decide) (by decide) (c311 (361,39) (by decide)),
   w81 (q := 590236260) (l := 45) (by decide) (by decide) (c311 (418,45) (by decide)),
   w81 (q := 590236374) (l := 51) (by decide) (by decide) (c311 (475,51) (by decide)),
   w81 (q := 590236488) (l := 58) (by decide) (by decide) (c311 (532,58) (by decide)),
   w81 (q := 590236621) (l := 67) (by decide) (by decide) (c311 (598,67) (by decide)),
   later (q := 590236792) rank590236715 (by decide),
   w82 (q := 590236963) (l := 0) (by decide) (by decide) (by simp),
   w82 (q := 590237001) (l := 2) (by decide) (by decide) (c312 (19,2) (by decide)),
   w82 (q := 590237039) (l := 4) (by decide) (by decide) (c312 (38,4) (by decide)),
   w82 (q := 590237077) (l := 7) (by decide) (by decide) (c312 (57,7) (by decide)),
   w82 (q := 590237134) (l := 11) (by decide) (by decide) (c312 (86,11) (by decide)),
   w82 (q := 590237210) (l := 15) (by decide) (by decide) (c312 (124,15) (by decide)),
   w82 (q := 590237286) (l := 18) (by decide) (by decide) (c312 (162,18) (by decide)),
   w82 (q := 590237343) (l := 21) (by decide) (by decide) (c312 (190,21) (by decide)),
   w82 (q := 590237400) (l := 23) (by decide) (by decide) (c312 (219,23) (by decide)),
   later (q := 590237438) rank590237437 (by decide),
   later (q := 590237495) rank590237494 (by decide),
   w83 (q := 590237533) (l := 0) (by decide) (by decide) (by simp), trivial⟩

theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certified values19 (fromRanks 19 values19 (by decide +kernel) (allRanks_sound counts19))
    (by decide +kernel) (by decide +kernel)

end W854.SparseTrajectory

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact W854.SparseTrajectory.slope16
  · exact W854.SparseTrajectory.slope17
  · exact W854.SparseTrajectory.slope18
  · exact W854.SparseTrajectory.slope19

#print axioms OMA.solution
