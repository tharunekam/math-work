import Frontier0
import Frontier1
import Frontier2
import Frontier3
import Frontier4
import Frontier5
import Frontier6
import Frontier7

namespace OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank12
open OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree
open OMA.Erdos142P23Suffix.FourTermInterval
open OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect0 : choose 22 front 19 10 6597069766656 (nextBoard 6597069766656) = true := by
  apply join 18 9 6597069766656
  · exact cut2
  · exact fun _ => cut3

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect1 : choose 22 front 20 11 4398046511104 (nextBoard 4398046511104) = true := by
  apply join 19 10 4398046511104
  · exact cut1
  · exact fun _ => connect0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect2 : choose 22 front 21 12 0 (nextBoard 0) = true := by
  apply join 20 11 0
  · exact cut0
  · exact fun _ => connect1

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect3 : choose 22 front 17 9 12094627905536 (nextBoard 12094627905536) = true := by
  apply join 16 8 12094627905536
  · exact cut6
  · exact fun _ => cut7

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect4 : choose 22 front 18 9 12094627905536 (nextBoard 12094627905536) = true := by
  apply join 17 8 12094627905536
  · exact connect3
  · exact fun _ => cut8

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect5 : choose 22 front 19 10 10995116277760 (nextBoard 10995116277760) = true := by
  apply join 18 9 10995116277760
  · exact cut5
  · exact fun _ => connect4

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect6 : choose 22 front 20 11 8796093022208 (nextBoard 8796093022208) = true := by
  apply join 19 10 8796093022208
  · exact cut4
  · exact fun _ => connect5

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect7 : choose 22 front 18 10 13194139533312 (nextBoard 13194139533312) = true := by
  apply join 17 9 13194139533312
  · exact cut9
  · exact fun _ => cut10

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect8 : choose 22 front 16 8 14843406974976 (nextBoard 14843406974976) = true := by
  apply join 15 7 14843406974976
  · exact cut12
  · exact fun _ => cut13

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect9 : choose 22 front 14 7 15118284881920 (nextBoard 15118284881920) = true := by
  apply join 13 6 15118284881920
  · exact cut14
  · exact fun _ => cut15

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect10 : choose 22 front 15 7 15118284881920 (nextBoard 15118284881920) = true := by
  apply join 14 6 15118284881920
  · exact connect9
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 15118284881920).testBit 36 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect11 : choose 22 front 16 7 15118284881920 (nextBoard 15118284881920) = true := by
  apply join 15 6 15118284881920
  · exact connect10
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 15118284881920).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect12 : choose 22 front 17 8 14843406974976 (nextBoard 14843406974976) = true := by
  apply join 16 7 14843406974976
  · exact connect8
  · exact fun _ => connect11

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect13 : choose 22 front 18 9 14293651161088 (nextBoard 14293651161088) = true := by
  apply join 17 8 14293651161088
  · exact cut11
  · exact fun _ => connect12

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect14 : choose 22 front 19 10 13194139533312 (nextBoard 13194139533312) = true := by
  apply join 18 9 13194139533312
  · exact connect7
  · exact fun _ => connect13

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect15 : choose 22 front 15 7 15805479649280 (nextBoard 15805479649280) = true := by
  apply join 14 6 15805479649280
  · exact cut18
  · exact fun _ => cut19

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect16 : choose 22 front 16 8 15668040695808 (nextBoard 15668040695808) = true := by
  apply join 15 7 15668040695808
  · exact cut17
  · exact fun _ => connect15

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect17 : choose 22 front 17 9 15393162788864 (nextBoard 15393162788864) = true := by
  apply join 16 8 15393162788864
  · exact cut16
  · exact fun _ => connect16

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect18 : choose 22 front 14 7 16217796509696 (nextBoard 16217796509696) = true := by
  apply join 13 6 16217796509696
  · exact cut21
  · exact fun _ => cut22

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect19 : choose 22 front 14 6 16286515986432 (nextBoard 16286515986432) = true := by
  apply join 13 5 16286515986432
  · exact cut23
  · exact fun _ => cut24

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect20 : choose 22 front 15 7 16217796509696 (nextBoard 16217796509696) = true := by
  apply join 14 6 16217796509696
  · exact connect18
  · exact fun _ => connect19

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect21 : choose 22 front 16 7 16217796509696 (nextBoard 16217796509696) = true := by
  apply join 15 6 16217796509696
  · exact connect20
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 16217796509696).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect22 : choose 22 front 17 8 15942918602752 (nextBoard 15942918602752) = true := by
  apply join 16 7 15942918602752
  · exact cut20
  · exact fun _ => connect21

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect23 : choose 22 front 18 9 15393162788864 (nextBoard 15393162788864) = true := by
  apply join 17 8 15393162788864
  · exact connect17
  · exact fun _ => connect22

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect24 : choose 22 front 19 9 15393162788864 (nextBoard 15393162788864) = true := by
  apply join 18 8 15393162788864
  · exact connect23
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 15393162788864).testBit 40 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect25 : choose 22 front 20 10 13194139533312 (nextBoard 13194139533312) = true := by
  apply join 19 9 13194139533312
  · exact connect14
  · exact fun _ => connect24

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect26 : choose 22 front 21 11 8796093022208 (nextBoard 8796093022208) = true := by
  apply join 20 10 8796093022208
  · exact connect6
  · exact fun _ => connect25

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect27 : choose 22 front 22 12 0 (nextBoard 0) = true := by
  apply join 21 11 0
  · exact connect2
  · exact fun _ => connect26

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect28 : choose 22 front 16 8 21440476741632 (nextBoard 21440476741632) = true := by
  apply join 15 7 21440476741632
  · exact cut28
  · exact fun _ => cut29

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect29 : choose 22 front 17 8 21440476741632 (nextBoard 21440476741632) = true := by
  apply join 16 7 21440476741632
  · exact connect28
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 21440476741632).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect30 : choose 22 front 18 9 20890720927744 (nextBoard 20890720927744) = true := by
  apply join 17 8 20890720927744
  · exact cut27
  · exact fun _ => connect29

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect31 : choose 22 front 19 10 19791209299968 (nextBoard 19791209299968) = true := by
  apply join 18 9 19791209299968
  · exact cut26
  · exact fun _ => connect30

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect32 : choose 22 front 20 11 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 19 10 17592186044416
  · exact cut25
  · exact fun _ => connect31

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect33 : choose 22 front 17 9 22539988369408 (nextBoard 22539988369408) = true := by
  apply join 16 8 22539988369408
  · exact cut31
  · exact fun _ => cut32

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect34 : choose 22 front 18 10 21990232555520 (nextBoard 21990232555520) = true := by
  apply join 17 9 21990232555520
  · exact cut30
  · exact fun _ => connect33

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect35 : choose 22 front 15 7 23776938950656 (nextBoard 23776938950656) = true := by
  apply join 14 6 23776938950656
  · exact cut35
  · exact fun _ => cut36

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect36 : choose 22 front 16 8 23639499997184 (nextBoard 23639499997184) = true := by
  apply join 15 7 23639499997184
  · exact cut34
  · exact fun _ => connect35

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect37 : choose 22 front 17 8 23639499997184 (nextBoard 23639499997184) = true := by
  apply join 16 7 23639499997184
  · exact connect36
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 23639499997184).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect38 : choose 22 front 18 9 23089744183296 (nextBoard 23089744183296) = true := by
  apply join 17 8 23089744183296
  · exact cut33
  · exact fun _ => connect37

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect39 : choose 22 front 19 10 21990232555520 (nextBoard 21990232555520) = true := by
  apply join 18 9 21990232555520
  · exact connect34
  · exact fun _ => connect38

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect40 : choose 22 front 15 7 24601572671488 (nextBoard 24601572671488) = true := by
  apply join 14 6 24601572671488
  · exact cut39
  · exact fun _ => cut40

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect41 : choose 22 front 16 8 24464133718016 (nextBoard 24464133718016) = true := by
  apply join 15 7 24464133718016
  · exact cut38
  · exact fun _ => connect40

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect42 : choose 22 front 17 9 24189255811072 (nextBoard 24189255811072) = true := by
  apply join 16 8 24189255811072
  · exact cut37
  · exact fun _ => connect41

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect43 : choose 22 front 15 8 24739011624960 (nextBoard 24739011624960) = true := by
  apply join 14 7 24739011624960
  · exact cut41
  · exact fun _ => cut42

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect44 : choose 22 front 16 8 24739011624960 (nextBoard 24739011624960) = true := by
  apply join 15 7 24739011624960
  · exact connect43
  · exact fun _ => cut43

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect45 : choose 22 front 15 7 25013889531904 (nextBoard 25013889531904) = true := by
  apply join 14 6 25013889531904
  · exact cut44
  · exact fun _ => cut45

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect46 : choose 22 front 12 6 25151328485376 (nextBoard 25151328485376) = true := by
  apply join 11 5 25151328485376
  · exact cut46
  · exact fun _ => cut47

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect47 : choose 22 front 13 6 25151328485376 (nextBoard 25151328485376) = true := by
  apply join 12 5 25151328485376
  · exact connect46
  · exact fun _ => cut48

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect48 : choose 22 front 14 6 25151328485376 (nextBoard 25151328485376) = true := by
  apply join 13 5 25151328485376
  · exact connect47
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 25151328485376).testBit 35 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect49 : choose 22 front 15 6 25151328485376 (nextBoard 25151328485376) = true := by
  apply join 14 5 25151328485376
  · exact connect48
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 25151328485376).testBit 36 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect50 : choose 22 front 16 7 25013889531904 (nextBoard 25013889531904) = true := by
  apply join 15 6 25013889531904
  · exact connect45
  · exact fun _ => connect49

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect51 : choose 22 front 17 8 24739011624960 (nextBoard 24739011624960) = true := by
  apply join 16 7 24739011624960
  · exact connect44
  · exact fun _ => connect50

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect52 : choose 22 front 18 9 24189255811072 (nextBoard 24189255811072) = true := by
  apply join 17 8 24189255811072
  · exact connect42
  · exact fun _ => connect51

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect53 : choose 22 front 15 8 25288767438848 (nextBoard 25288767438848) = true := by
  apply join 14 7 25288767438848
  · exact cut49
  · exact fun _ => cut50

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect54 : choose 22 front 14 6 25494925869056 (nextBoard 25494925869056) = true := by
  apply join 13 5 25494925869056
  · exact cut52
  · exact fun _ => cut53

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect55 : choose 22 front 15 7 25426206392320 (nextBoard 25426206392320) = true := by
  apply join 14 6 25426206392320
  · exact cut51
  · exact fun _ => connect54

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect56 : choose 22 front 16 8 25288767438848 (nextBoard 25288767438848) = true := by
  apply join 15 7 25288767438848
  · exact connect53
  · exact fun _ => connect55

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect57 : choose 22 front 17 8 25288767438848 (nextBoard 25288767438848) = true := by
  apply join 16 7 25288767438848
  · exact connect56
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 25288767438848).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect58 : choose 22 front 18 8 25288767438848 (nextBoard 25288767438848) = true := by
  apply join 17 7 25288767438848
  · exact connect57
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 25288767438848).testBit 39 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect59 : choose 22 front 19 9 24189255811072 (nextBoard 24189255811072) = true := by
  apply join 18 8 24189255811072
  · exact connect52
  · exact fun _ => connect58

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect60 : choose 22 front 20 10 21990232555520 (nextBoard 21990232555520) = true := by
  apply join 19 9 21990232555520
  · exact connect39
  · exact fun _ => connect59

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect61 : choose 22 front 21 11 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 20 10 17592186044416
  · exact connect32
  · exact fun _ => connect60

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect62 : choose 22 front 17 9 26938034880512 (nextBoard 26938034880512) = true := by
  apply join 16 8 26938034880512
  · exact cut55
  · exact fun _ => cut56

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect63 : choose 22 front 18 10 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 17 9 26388279066624
  · exact cut54
  · exact fun _ => connect62

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect64 : choose 22 front 17 9 27487790694400 (nextBoard 27487790694400) = true := by
  apply join 16 8 27487790694400
  · exact cut57
  · exact fun _ => cut58

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect65 : choose 22 front 16 8 28037546508288 (nextBoard 28037546508288) = true := by
  apply join 15 7 28037546508288
  · exact cut59
  · exact fun _ => cut60

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect66 : choose 22 front 14 7 28312424415232 (nextBoard 28312424415232) = true := by
  apply join 13 6 28312424415232
  · exact cut61
  · exact fun _ => cut62

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect67 : choose 22 front 15 7 28312424415232 (nextBoard 28312424415232) = true := by
  apply join 14 6 28312424415232
  · exact connect66
  · exact fun _ => cut63

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect68 : choose 22 front 16 7 28312424415232 (nextBoard 28312424415232) = true := by
  apply join 15 6 28312424415232
  · exact connect67
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 28312424415232).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect69 : choose 22 front 17 8 28037546508288 (nextBoard 28037546508288) = true := by
  apply join 16 7 28037546508288
  · exact connect65
  · exact fun _ => connect68

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect70 : choose 22 front 18 9 27487790694400 (nextBoard 27487790694400) = true := by
  apply join 17 8 27487790694400
  · exact connect64
  · exact fun _ => connect69

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect71 : choose 22 front 19 10 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 18 9 26388279066624
  · exact connect63
  · exact fun _ => connect70

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect72 : choose 22 front 16 8 28862180229120 (nextBoard 28862180229120) = true := by
  apply join 15 7 28862180229120
  · exact cut65
  · exact fun _ => cut66

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect73 : choose 22 front 17 9 28587302322176 (nextBoard 28587302322176) = true := by
  apply join 16 8 28587302322176
  · exact cut64
  · exact fun _ => connect72

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect74 : choose 22 front 15 8 29137058136064 (nextBoard 29137058136064) = true := by
  apply join 14 7 29137058136064
  · exact cut67
  · exact fun _ => cut68

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect75 : choose 22 front 16 8 29137058136064 (nextBoard 29137058136064) = true := by
  apply join 15 7 29137058136064
  · exact connect74
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 29137058136064).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect76 : choose 22 front 13 6 29480655519744 (nextBoard 29480655519744) = true := by
  apply join 12 5 29480655519744
  · exact cut70
  · exact fun _ => cut71

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect77 : choose 22 front 14 6 29480655519744 (nextBoard 29480655519744) = true := by
  apply join 13 5 29480655519744
  · exact connect76
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 29480655519744).testBit 35 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect78 : choose 22 front 15 7 29411936043008 (nextBoard 29411936043008) = true := by
  apply join 14 6 29411936043008
  · exact cut69
  · exact fun _ => connect77

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect79 : choose 22 front 16 7 29411936043008 (nextBoard 29411936043008) = true := by
  apply join 15 6 29411936043008
  · exact connect78
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 29411936043008).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect80 : choose 22 front 17 8 29137058136064 (nextBoard 29137058136064) = true := by
  apply join 16 7 29137058136064
  · exact connect75
  · exact fun _ => connect79

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect81 : choose 22 front 18 9 28587302322176 (nextBoard 28587302322176) = true := by
  apply join 17 8 28587302322176
  · exact connect73
  · exact fun _ => connect80

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect82 : choose 22 front 15 8 29686813949952 (nextBoard 29686813949952) = true := by
  apply join 14 7 29686813949952
  · exact cut72
  · exact fun _ => cut73

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect83 : choose 22 front 15 7 29824252903424 (nextBoard 29824252903424) = true := by
  apply join 14 6 29824252903424
  · exact cut74
  · exact fun _ => cut75

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect84 : choose 22 front 16 8 29686813949952 (nextBoard 29686813949952) = true := by
  apply join 15 7 29686813949952
  · exact connect82
  · exact fun _ => connect83

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect85 : choose 22 front 13 7 29961691856896 (nextBoard 29961691856896) = true := by
  apply join 12 6 29961691856896
  · exact cut76
  · exact fun _ => cut77

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect86 : choose 22 front 14 7 29961691856896 (nextBoard 29961691856896) = true := by
  apply join 13 6 29961691856896
  · exact connect85
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 29961691856896).testBit 35 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect87 : choose 22 front 15 7 29961691856896 (nextBoard 29961691856896) = true := by
  apply join 14 6 29961691856896
  · exact connect86
  · exact fun _ => cut78

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect88 : choose 22 front 12 5 30167850287104 (nextBoard 30167850287104) = true := by
  apply join 11 4 30167850287104
  · exact cut80
  · exact fun _ => cut81

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect89 : choose 22 front 13 5 30167850287104 (nextBoard 30167850287104) = true := by
  apply join 12 4 30167850287104
  · exact connect88
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 30167850287104).testBit 34 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect90 : choose 22 front 14 5 30167850287104 (nextBoard 30167850287104) = true := by
  apply join 13 4 30167850287104
  · exact connect89
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 30167850287104).testBit 35 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect91 : choose 22 front 15 6 30099130810368 (nextBoard 30099130810368) = true := by
  apply join 14 5 30099130810368
  · exact cut79
  · exact fun _ => connect90

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect92 : choose 22 front 16 7 29961691856896 (nextBoard 29961691856896) = true := by
  apply join 15 6 29961691856896
  · exact connect87
  · exact fun _ => connect91

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect93 : choose 22 front 17 8 29686813949952 (nextBoard 29686813949952) = true := by
  apply join 16 7 29686813949952
  · exact connect84
  · exact fun _ => connect92

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect94 : choose 22 front 13 7 30236569763840 (nextBoard 30236569763840) = true := by
  apply join 12 6 30236569763840
  · exact cut82
  · exact fun _ => cut83

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect95 : choose 22 front 13 6 30270929502208 (nextBoard 30270929502208) = true := by
  apply join 12 5 30270929502208
  · exact cut84
  · exact fun _ => cut85

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect96 : choose 22 front 14 7 30236569763840 (nextBoard 30236569763840) = true := by
  apply join 13 6 30236569763840
  · exact connect94
  · exact fun _ => connect95

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect97 : choose 22 front 13 5 30339648978944 (nextBoard 30339648978944) = true := by
  apply join 12 4 30339648978944
  · exact cut87
  · exact fun _ => cut88

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect98 : choose 22 front 14 6 30305289240576 (nextBoard 30305289240576) = true := by
  apply join 13 5 30305289240576
  · exact cut86
  · exact fun _ => connect97

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect99 : choose 22 front 15 7 30236569763840 (nextBoard 30236569763840) = true := by
  apply join 14 6 30236569763840
  · exact connect96
  · exact fun _ => connect98

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect100 : choose 22 front 16 7 30236569763840 (nextBoard 30236569763840) = true := by
  apply join 15 6 30236569763840
  · exact connect99
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 30236569763840).testBit 37 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect101 : choose 22 front 17 7 30236569763840 (nextBoard 30236569763840) = true := by
  apply join 16 6 30236569763840
  · exact connect100
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 30236569763840).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect102 : choose 22 front 18 8 29686813949952 (nextBoard 29686813949952) = true := by
  apply join 17 7 29686813949952
  · exact connect93
  · exact fun _ => connect101

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect103 : choose 22 front 19 9 28587302322176 (nextBoard 28587302322176) = true := by
  apply join 18 8 28587302322176
  · exact connect81
  · exact fun _ => connect102

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect104 : choose 22 front 20 10 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 19 9 26388279066624
  · exact connect71
  · exact fun _ => connect103

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect105 : choose 22 front 15 7 31198642438144 (nextBoard 31198642438144) = true := by
  apply join 14 6 31198642438144
  · exact cut91
  · exact fun _ => cut92

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect106 : choose 22 front 16 8 31061203484672 (nextBoard 31061203484672) = true := by
  apply join 15 7 31061203484672
  · exact cut90
  · exact fun _ => connect105

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect107 : choose 22 front 17 9 30786325577728 (nextBoard 30786325577728) = true := by
  apply join 16 8 30786325577728
  · exact cut89
  · exact fun _ => connect106

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect108 : choose 22 front 15 7 31473520345088 (nextBoard 31473520345088) = true := by
  apply join 14 6 31473520345088
  · exact cut94
  · exact fun _ => cut95

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect109 : choose 22 front 16 8 31336081391616 (nextBoard 31336081391616) = true := by
  apply join 15 7 31336081391616
  · exact cut93
  · exact fun _ => connect108

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect110 : choose 22 front 14 7 31610959298560 (nextBoard 31610959298560) = true := by
  apply join 13 6 31610959298560
  · exact cut96
  · exact fun _ => cut97

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect111 : choose 22 front 14 6 31679678775296 (nextBoard 31679678775296) = true := by
  apply join 13 5 31679678775296
  · exact cut98
  · exact fun _ => cut99

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect112 : choose 22 front 15 7 31610959298560 (nextBoard 31610959298560) = true := by
  apply join 14 6 31610959298560
  · exact connect110
  · exact fun _ => connect111

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect113 : choose 22 front 13 6 31748398252032 (nextBoard 31748398252032) = true := by
  apply join 12 5 31748398252032
  · exact cut100
  · exact fun _ => cut101

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect114 : choose 22 front 13 5 31782757990400 (nextBoard 31782757990400) = true := by
  apply join 12 4 31782757990400
  · exact cut102
  · exact fun _ => cut103

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect115 : choose 22 front 14 6 31748398252032 (nextBoard 31748398252032) = true := by
  apply join 13 5 31748398252032
  · exact connect113
  · exact fun _ => connect114

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect116 : choose 22 front 15 6 31748398252032 (nextBoard 31748398252032) = true := by
  apply join 14 5 31748398252032
  · exact connect115
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 31748398252032).testBit 36 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect117 : choose 22 front 16 7 31610959298560 (nextBoard 31610959298560) = true := by
  apply join 15 6 31610959298560
  · exact connect112
  · exact fun _ => connect116

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect118 : choose 22 front 17 8 31336081391616 (nextBoard 31336081391616) = true := by
  apply join 16 7 31336081391616
  · exact connect109
  · exact fun _ => connect117

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect119 : choose 22 front 18 9 30786325577728 (nextBoard 30786325577728) = true := by
  apply join 17 8 30786325577728
  · exact connect107
  · exact fun _ => connect118

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect120 : choose 22 front 15 8 31885837205504 (nextBoard 31885837205504) = true := by
  apply join 14 7 31885837205504
  · exact cut104
  · exact fun _ => cut105

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect121 : choose 22 front 14 6 32091995635712 (nextBoard 32091995635712) = true := by
  apply join 13 5 32091995635712
  · exact cut107
  · exact fun _ => cut108

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect122 : choose 22 front 15 7 32023276158976 (nextBoard 32023276158976) = true := by
  apply join 14 6 32023276158976
  · exact cut106
  · exact fun _ => connect121

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect123 : choose 22 front 16 8 31885837205504 (nextBoard 31885837205504) = true := by
  apply join 15 7 31885837205504
  · exact connect120
  · exact fun _ => connect122

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect124 : choose 22 front 17 8 31885837205504 (nextBoard 31885837205504) = true := by
  apply join 16 7 31885837205504
  · exact connect123
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 31885837205504).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect125 : choose 22 front 13 7 32435593019392 (nextBoard 32435593019392) = true := by
  apply join 12 6 32435593019392
  · exact cut109
  · exact fun _ => cut110

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect126 : choose 22 front 13 6 32469952757760 (nextBoard 32469952757760) = true := by
  apply join 12 5 32469952757760
  · exact cut111
  · exact fun _ => cut112

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect127 : choose 22 front 14 7 32435593019392 (nextBoard 32435593019392) = true := by
  apply join 13 6 32435593019392
  · exact connect125
  · exact fun _ => connect126

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect128 : choose 22 front 14 6 32504312496128 (nextBoard 32504312496128) = true := by
  apply join 13 5 32504312496128
  · exact cut113
  · exact fun _ => cut114

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect129 : choose 22 front 15 7 32435593019392 (nextBoard 32435593019392) = true := by
  apply join 14 6 32435593019392
  · exact connect127
  · exact fun _ => connect128

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect130 : choose 22 front 11 5 32581621907456 (nextBoard 32581621907456) = true := by
  apply join 10 4 32581621907456
  · exact cut116
  · exact fun _ => cut117

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect131 : choose 22 front 12 6 32573031972864 (nextBoard 32573031972864) = true := by
  apply join 11 5 32573031972864
  · exact cut115
  · exact fun _ => connect130

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect132 : choose 22 front 13 6 32573031972864 (nextBoard 32573031972864) = true := by
  apply join 12 5 32573031972864
  · exact connect131
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32573031972864).testBit 34 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect133 : choose 22 front 11 5 32607391711232 (nextBoard 32607391711232) = true := by
  apply join 10 4 32607391711232
  · exact cut118
  · exact fun _ => cut119

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect134 : choose 22 front 12 5 32607391711232 (nextBoard 32607391711232) = true := by
  apply join 11 4 32607391711232
  · exact connect133
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32607391711232).testBit 33 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect135 : choose 22 front 13 5 32607391711232 (nextBoard 32607391711232) = true := by
  apply join 12 4 32607391711232
  · exact connect134
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32607391711232).testBit 34 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect136 : choose 22 front 14 6 32573031972864 (nextBoard 32573031972864) = true := by
  apply join 13 5 32573031972864
  · exact connect132
  · exact fun _ => connect135

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect137 : choose 22 front 8 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 7 3 32676111187968
  · exact cut121
  · exact fun _ => cut122

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect138 : choose 22 front 9 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 8 3 32676111187968
  · exact connect137
  · exact fun _ => cut123

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect139 : choose 22 front 10 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 9 3 32676111187968
  · exact connect138
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32676111187968).testBit 31 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect140 : choose 22 front 11 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 10 3 32676111187968
  · exact connect139
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32676111187968).testBit 32 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect141 : choose 22 front 12 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 11 3 32676111187968
  · exact connect140
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32676111187968).testBit 33 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect142 : choose 22 front 13 4 32676111187968 (nextBoard 32676111187968) = true := by
  apply join 12 3 32676111187968
  · exact connect141
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32676111187968).testBit 34 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect143 : choose 22 front 14 5 32641751449600 (nextBoard 32641751449600) = true := by
  apply join 13 4 32641751449600
  · exact cut120
  · exact fun _ => connect142

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect144 : choose 22 front 15 6 32573031972864 (nextBoard 32573031972864) = true := by
  apply join 14 5 32573031972864
  · exact connect136
  · exact fun _ => connect143

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect145 : choose 22 front 16 7 32435593019392 (nextBoard 32435593019392) = true := by
  apply join 15 6 32435593019392
  · exact connect129
  · exact fun _ => connect144

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect146 : choose 22 front 17 7 32435593019392 (nextBoard 32435593019392) = true := by
  apply join 16 6 32435593019392
  · exact connect145
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 32435593019392).testBit 38 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect147 : choose 22 front 18 8 31885837205504 (nextBoard 31885837205504) = true := by
  apply join 17 7 31885837205504
  · exact connect124
  · exact fun _ => connect146

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect148 : choose 22 front 19 9 30786325577728 (nextBoard 30786325577728) = true := by
  apply join 18 8 30786325577728
  · exact connect119
  · exact fun _ => connect147

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect149 : choose 22 front 20 9 30786325577728 (nextBoard 30786325577728) = true := by
  apply join 19 8 30786325577728
  · exact connect148
  · exact fun h => False.elim ((by decide +kernel : (nextBoard 30786325577728).testBit 41 ≠ true) h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect150 : choose 22 front 21 10 26388279066624 (nextBoard 26388279066624) = true := by
  apply join 20 9 26388279066624
  · exact connect104
  · exact fun _ => connect149

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect151 : choose 22 front 22 11 17592186044416 (nextBoard 17592186044416) = true := by
  apply join 21 10 17592186044416
  · exact connect61
  · exact fun _ => connect150

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem connect152 : choose 22 front 23 12 0 (nextBoard 0) = true := by
  apply join 22 11 0
  · exact connect27
  · exact fun _ => connect151

theorem all_words {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (suffix : count s 22 23 = 12) : ∃ word, word ∈ inventory.words ∧ Known s word := by
  refine rank_covers free left 12 suffix inventory.has ?_ connect152
  intro word held hit
  exact ⟨word, inventory.has_mem word hit, held⟩
#print axioms all_words
end OMA.Erdos142P23Suffix.Erdos142Interval90.ClosedRank12
