import Traversal
import WindowDefs
import WitnessTable

namespace W115Phantom

def largeState0 : SearchState := rootState
def largeState34 : SearchState := [3,5,7,19].foldl childState largeState0
def largeState41 : SearchState := [31,223,607].foldl childState largeState34
def largeState46 : SearchState := [3967,7933].foldl childState largeState41
def largeState141 : SearchState := [3967,8191,16381,126943,262147,524287,1048573].foldl childState largeState41
def largeState142 : SearchState := [16248703].foldl childState largeState141
def largeState150 : SearchState := [116916223,1073758207].foldl childState largeState142
def largeState155 : SearchState := [4295032831].foldl childState largeState150
def largeState300 : SearchState := [116916223,1272971263].foldl childState largeState142
def largeState367 : SearchState := [116916223,2079833983].foldl childState largeState142
def largeState368 : SearchState := [2147477503].foldl childState largeState367
def largeState422 : SearchState := [5091943327].foldl childState largeState368
def largeState520 : SearchState := [2147483647].foldl childState largeState367
def largeState525 : SearchState := [4295032831,17180131327].foldl childState largeState520
def largeState531 : SearchState := [34360131583,274881314803,4259499997183].foldl childState largeState525
def largeState534 : SearchState := [4398113619967,70369549481983].foldl childState largeState531
def largeState535 : SearchState := [70369817919487].foldl childState largeState534
def largeState545 : SearchState := [72059793061183231].foldl childState largeState535
def largeState548 : SearchState := [144088799796789247].foldl childState largeState545
def largeState586 : SearchState := [144119586155921407].foldl childState largeState545
def largeState610 : SearchState := [1366863343268115487,2305843009213693951].foldl childState largeState586
def largeState697 : SearchState := [2305420796748627967].foldl childState largeState586
def largeState792 : SearchState := [2305843009213693951].foldl childState largeState586
def largeState922 : SearchState := [85428633071127361].foldl childState largeState535
def largeState949 : SearchState := [144119586155921407].foldl childState largeState922
def largeState1022 : SearchState := [170857266142254721].foldl childState largeState922
def largeState1026 : SearchState := [288234774198222847,2305420796748627967].foldl childState largeState1022
def largeState1099 : SearchState := [288234774198222847,2305455974677741663].foldl childState largeState1022
def largeState1288 : SearchState := [85428958954239007].foldl childState largeState535
def largeState1367 : SearchState := [144088799796789247].foldl childState largeState535
def largeState1462 : SearchState := [144119586155921407].foldl childState largeState535
def largeState1463 : SearchState := [288234774198222847].foldl childState largeState1462
def largeState1607 : SearchState := [83426717723911,562956395855863].foldl childState largeState534
def largeState1608 : SearchState := [4503668346847231].foldl childState largeState1607
def largeState1609 : SearchState := [4503737066323951].foldl childState largeState1608
def largeState1613 : SearchState := [144088799796789247].foldl childState largeState1609
def largeState1677 : SearchState := [144119586122366431,144119586155921407].foldl childState largeState1609
def largeState1835 : SearchState := [4503805788946447,72059793061183231].foldl childState largeState1608
def largeState1857 : SearchState := [144119586155921407].foldl childState largeState1835
def largeState2005 : SearchState := [4503805788946447,144088799796789247].foldl childState largeState1608
def largeState2099 : SearchState := [4503805788946447,144119586155921407].foldl childState largeState1608
def largeState2100 : SearchState := [288234774198222847].foldl childState largeState2099
def largeState2231 : SearchState := [9007310923464703,9007336691597311].foldl childState largeState1608
def largeState2311 : SearchState := [9007310923464703,9007474134745087].foldl childState largeState1608
def largeState2313 : SearchState := [72059793061183231].foldl childState largeState2311
def largeState2333 : SearchState := [144119586155921407].foldl childState largeState2313
def largeState2464 : SearchState := [144088799796789247].foldl childState largeState2311
def largeState2559 : SearchState := [144119586155921407,288234774198222847].foldl childState largeState2311
def largeState2708 : SearchState := [9007336691597311].foldl childState largeState1608
def largeState2803 : SearchState := [9007474134745087].foldl childState largeState1608
def largeState2895 : SearchState := [4503737066323951].foldl childState largeState1607
def largeState2896 : SearchState := [4503805788946447].foldl childState largeState2895
def largeState2934 : SearchState := [144119586122366431].foldl childState largeState2896
def largeState3005 : SearchState := [9007310923464703].foldl childState largeState2895
def largeState3041 : SearchState := [9007474134745087,144119586122366431].foldl childState largeState3005
def largeState3170 : SearchState := [4503805788946447].foldl childState largeState1607
def largeState3171 : SearchState := [9007310923464703].foldl childState largeState3170
def largeState3209 : SearchState := [9007474134745087].foldl childState largeState3171
def largeState3211 : SearchState := [72059793061183231].foldl childState largeState3209
def largeState3343 : SearchState := [144119586155921407].foldl childState largeState3209
def largeState3469 : SearchState := [9007474134745087].foldl childState largeState3170
def largeState3665 : SearchState := [4398113619967,70369817919487,83426717723911].foldl childState largeState531
def largeState3667 : SearchState := [4503668346847231].foldl childState largeState3665
def largeState3913 : SearchState := [34360786951,274881314803].foldl childState largeState525
def largeState3923 : SearchState := [4259499997183].foldl childState largeState3913
def largeState3924 : SearchState := [4398113619967].foldl childState largeState3923
def largeState3930 : SearchState := [70369817919487,83426717723911,4503668346847231].foldl childState largeState3924
def largeState4063 : SearchState := [4398180729727,70369817919487,83426717723911,4503668346847231].foldl childState largeState3923
def largeState4322 : SearchState := [5091943327].foldl childState largeState520
def largeState4327 : SearchState := [10183886653,34360786951,4259499997183].foldl childState largeState4322
def largeState4336 : SearchState := [4398113619967].foldl childState largeState4327
def largeState4622 : SearchState := [116916223,2147477503].foldl childState largeState142
def largeState4623 : SearchState := [2147483647].foldl childState largeState4622
def largeState4790 : SearchState := [116916223,2147483647].foldl childState largeState142
def largeState4905 : SearchState := [116917561].foldl childState largeState142
def largeState4907 : SearchState := [1073758207].foldl childState largeState4905
def largeState4947 : SearchState := [4295032831].foldl childState largeState4907
def largeState4971 : SearchState := [17180131327].foldl childState largeState4947
def largeState5114 : SearchState := [1272971263].foldl childState largeState4905
def largeState5200 : SearchState := [2079833983].foldl childState largeState4905
def largeState5214 : SearchState := [2147477503,4295032831].foldl childState largeState5200
def largeState5300 : SearchState := [2147483647].foldl childState largeState5200
def largeState5324 : SearchState := [4295032831,17180131327].foldl childState largeState5300
def largeState5367 : SearchState := [34360786951,274881314803].foldl childState largeState5324
def largeState5520 : SearchState := [3741361951].foldl childState largeState5200
def largeState5613 : SearchState := [2147477503].foldl childState largeState4905
def largeState5614 : SearchState := [2147483647].foldl childState largeState5613
def largeState5636 : SearchState := [4295032831].foldl childState largeState5614
def largeState5778 : SearchState := [2147483647].foldl childState largeState4905
def largeState5891 : SearchState := [318184543].foldl childState largeState142
def largeState5957 : SearchState := [318246457].foldl childState largeState142
def largeState6018 : SearchState := [467579263].foldl childState largeState142
def largeState6216 : SearchState := [3967,8191,16381,131071,262147].foldl childState largeState41
def largeState6218 : SearchState := [524287,1048573].foldl childState largeState6216
def largeState6228 : SearchState := [4194271,19886533].foldl childState largeState6218
def largeState6271 : SearchState := [33554167,2079874297].foldl childState largeState6228
def largeState6320 : SearchState := [33554167,2147477503].foldl childState largeState6228
def largeState6349 : SearchState := [4159764463].foldl childState largeState6320
def largeState6421 : SearchState := [33554167,2147483647].foldl childState largeState6228
def largeState6422 : SearchState := [2545476223].foldl childState largeState6421
def largeState6530 : SearchState := [4295032831].foldl childState largeState6421
def largeState6621 : SearchState := [33554167,2545476223].foldl childState largeState6228
def largeState6622 : SearchState := [4159764463].foldl childState largeState6621
def largeState6747 : SearchState := [33554167,4159764463].foldl childState largeState6228
def largeState6849 : SearchState := [4194271,33548287].foldl childState largeState6218
def largeState6851 : SearchState := [33554167,69304831].foldl childState largeState6849
def largeState6853 : SearchState := [519962623,1073733343].foldl childState largeState6851
def largeState6951 : SearchState := [1073733343].foldl childState largeState6851
def largeState7067 : SearchState := [33554167,116916223].foldl childState largeState6849
def largeState7068 : SearchState := [318246457].foldl childState largeState7067
def largeState7231 : SearchState := [33554167,116917561].foldl childState largeState6849
def largeState7403 : SearchState := [524287,1769281].foldl childState largeState6216
def largeState7575 : SearchState := [3967,8191,19423].foldl childState largeState41
def largeState7576 : SearchState := [126943].foldl childState largeState7575
def largeState7577 : SearchState := [131071].foldl childState largeState7576
def largeState7581 : SearchState := [155383,524287].foldl childState largeState7577
def largeState7589 : SearchState := [4194271,16248703,33554167,233803903].foldl childState largeState7581
def largeState7682 : SearchState := [4194271,16248703,33554167,1073733343].foldl childState largeState7581
def largeState7842 : SearchState := [4194271,16777183].foldl childState largeState7581
def largeState7845 : SearchState := [33554167,233803903].foldl childState largeState7842
def largeState7848 : SearchState := [1073733343,1073758207].foldl childState largeState7845
def largeState7995 : SearchState := [33554167,259979263].foldl childState largeState7842
def largeState7997 : SearchState := [1073733343,1073758207].foldl childState largeState7995
def largeState8042 : SearchState := [2147483647].foldl childState largeState7997
def largeState8176 : SearchState := [1073758207].foldl childState largeState7995
def largeState8385 : SearchState := [262111,524221,524287,1048573].foldl childState largeState7577
def largeState8391 : SearchState := [16248703,67108351,116916223,536866807].foldl childState largeState8385
def largeState8558 : SearchState := [262147].foldl childState largeState7577
def largeState8705 : SearchState := [131071].foldl childState largeState7575
def largeState8706 : SearchState := [155383].foldl childState largeState8705
def largeState8708 : SearchState := [262111,262147].foldl childState largeState8706
def largeState8709 : SearchState := [524221].foldl childState largeState8708
def largeState8711 : SearchState := [1769281].foldl childState largeState8709
def largeState8718 : SearchState := [67108351,536866807,2147483647].foldl childState largeState8711
def largeState8788 : SearchState := [67108351,536866807,4295032831].foldl childState largeState8711
def largeState8996 : SearchState := [2031103,16248823,67108351,116917561].foldl childState largeState8709
def largeState9098 : SearchState := [524287,1769281,67108351,536866807].foldl childState largeState8708
def largeState9101 : SearchState := [2147483647,4295032831].foldl childState largeState9098
def largeState9142 : SearchState := [34360131583,34360786951].foldl childState largeState9101
def largeState9241 : SearchState := [34360786951].foldl childState largeState9101
def largeState9320 : SearchState := [2147483647,5091590143].foldl childState largeState9098
def largeState9521 : SearchState := [524287,2031103].foldl childState largeState8708
def largeState9561 : SearchState := [16248823,67108351,116917561].foldl childState largeState9521
def largeState9648 : SearchState := [16777183].foldl childState largeState9521
def largeState9806 : SearchState := [262147].foldl childState largeState8706
def largeState10138 : SearchState := [3,5,7,31].foldl childState largeState0
def largeState10258 : SearchState := [3,7].foldl childState largeState0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass155 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState155 = true := by
  decide +kernel

theorem largeImpossible155 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState155 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass155

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass422 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState422 = true := by
  decide +kernel

theorem largeImpossible422 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState422 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass422

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass610 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState610 = true := by
  decide +kernel

theorem largeImpossible610 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState610 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass610

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass792 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState792 = true := by
  decide +kernel

theorem largeImpossible792 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState792 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass792

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass697 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState697 = true := by
  decide +kernel

theorem largeImpossible697 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState697 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass697

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass586 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState610,largeState697,largeState792] 7 largeState586 = true := by
  decide +kernel

theorem largeImpossible586 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState586 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible610 m) (frontier_cons (largeImpossible697 m) (frontier_cons (largeImpossible792 m) frontier_nil))) _ _ largePass586

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass548 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState548 = true := by
  decide +kernel

theorem largeImpossible548 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState548 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass548

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1026 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState1026 = true := by
  decide +kernel

theorem largeImpossible1026 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1026 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1026

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1099 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState1099 = true := by
  decide +kernel

theorem largeImpossible1099 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1099 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1099

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1022 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1026,largeState1099] 8 largeState1022 = true := by
  decide +kernel

theorem largeImpossible1022 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1022 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1026 m) (frontier_cons (largeImpossible1099 m) frontier_nil)) _ _ largePass1022

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass949 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState949 = true := by
  decide +kernel

theorem largeImpossible949 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState949 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass949

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1463 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 5 largeState1463 = true := by
  decide +kernel

theorem largeImpossible1463 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1463 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1463

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1288 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState1288 = true := by
  decide +kernel

theorem largeImpossible1288 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1288 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1288

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1367 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState1367 = true := by
  decide +kernel

theorem largeImpossible1367 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1367 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1367

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass922 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState949,largeState1022] 6 largeState922 = true := by
  decide +kernel

theorem largeImpossible922 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState922 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible949 m) (frontier_cons (largeImpossible1022 m) frontier_nil)) _ _ largePass922

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass545 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState548,largeState586] 5 largeState545 = true := by
  decide +kernel

theorem largeImpossible545 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState545 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible548 m) (frontier_cons (largeImpossible586 m) frontier_nil)) _ _ largePass545

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1462 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1463] 5 largeState1462 = true := by
  decide +kernel

theorem largeImpossible1462 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1462 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1463 m) frontier_nil) _ _ largePass1462

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1677 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState1677 = true := by
  decide +kernel

theorem largeImpossible1677 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1677 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1677

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1613 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState1613 = true := by
  decide +kernel

theorem largeImpossible1613 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1613 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1613

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1857 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState1857 = true := by
  decide +kernel

theorem largeImpossible1857 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1857 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass1857

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2100 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState2100 = true := by
  decide +kernel

theorem largeImpossible2100 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2100 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2100

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1835 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1857] 7 largeState1835 = true := by
  decide +kernel

theorem largeImpossible1835 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1835 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1857 m) frontier_nil) _ _ largePass1835

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2005 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState2005 = true := by
  decide +kernel

theorem largeImpossible2005 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2005 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2005

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2099 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState2100] 6 largeState2099 = true := by
  decide +kernel

theorem largeImpossible2099 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2099 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible2100 m) frontier_nil) _ _ largePass2099

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2333 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState2333 = true := by
  decide +kernel

theorem largeImpossible2333 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2333 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2333

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2559 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState2559 = true := by
  decide +kernel

theorem largeImpossible2559 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2559 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2559

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2313 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState2333] 6 largeState2313 = true := by
  decide +kernel

theorem largeImpossible2313 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2313 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible2333 m) frontier_nil) _ _ largePass2313

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2464 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState2464 = true := by
  decide +kernel

theorem largeImpossible2464 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2464 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2464

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2311 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState2313,largeState2464,largeState2559] 7 largeState2311 = true := by
  decide +kernel

theorem largeImpossible2311 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2311 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible2313 m) (frontier_cons (largeImpossible2464 m) (frontier_cons (largeImpossible2559 m) frontier_nil))) _ _ largePass2311

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2231 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState2231 = true := by
  decide +kernel

theorem largeImpossible2231 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2231 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2231

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1609 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1613,largeState1677] 7 largeState1609 = true := by
  decide +kernel

theorem largeImpossible1609 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1609 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1613 m) (frontier_cons (largeImpossible1677 m) frontier_nil)) _ _ largePass1609

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2708 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState2708 = true := by
  decide +kernel

theorem largeImpossible2708 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2708 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2708

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2803 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState2803 = true := by
  decide +kernel

theorem largeImpossible2803 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2803 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2803

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2934 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState2934 = true := by
  decide +kernel

theorem largeImpossible2934 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2934 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass2934

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3041 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState3041 = true := by
  decide +kernel

theorem largeImpossible3041 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3041 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3041

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3005 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3041] 9 largeState3005 = true := by
  decide +kernel

theorem largeImpossible3005 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3005 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3041 m) frontier_nil) _ _ largePass3005

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2896 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState2934] 9 largeState2896 = true := by
  decide +kernel

theorem largeImpossible2896 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2896 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible2934 m) frontier_nil) _ _ largePass2896

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3211 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState3211 = true := by
  decide +kernel

theorem largeImpossible3211 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3211 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3211

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3343 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState3343 = true := by
  decide +kernel

theorem largeImpossible3343 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3343 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3343

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3209 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3211,largeState3343] 7 largeState3209 = true := by
  decide +kernel

theorem largeImpossible3209 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3209 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3211 m) (frontier_cons (largeImpossible3343 m) frontier_nil)) _ _ largePass3209

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3171 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3209] 7 largeState3171 = true := by
  decide +kernel

theorem largeImpossible3171 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3171 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3209 m) frontier_nil) _ _ largePass3171

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3469 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState3469 = true := by
  decide +kernel

theorem largeImpossible3469 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3469 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3469

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1608 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1609,largeState1835,largeState2005,largeState2099,largeState2231,largeState2311,largeState2708,largeState2803] 8 largeState1608 = true := by
  decide +kernel

theorem largeImpossible1608 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1608 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1609 m) (frontier_cons (largeImpossible1835 m) (frontier_cons (largeImpossible2005 m) (frontier_cons (largeImpossible2099 m) (frontier_cons (largeImpossible2231 m) (frontier_cons (largeImpossible2311 m) (frontier_cons (largeImpossible2708 m) (frontier_cons (largeImpossible2803 m) frontier_nil)))))))) _ _ largePass1608

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3170 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3171,largeState3469] 8 largeState3170 = true := by
  decide +kernel

theorem largeImpossible3170 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3170 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3171 m) (frontier_cons (largeImpossible3469 m) frontier_nil)) _ _ largePass3170

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass2895 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState2896,largeState3005] 7 largeState2895 = true := by
  decide +kernel

theorem largeImpossible2895 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState2895 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible2896 m) (frontier_cons (largeImpossible3005 m) frontier_nil)) _ _ largePass2895

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass1607 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState1608,largeState2895,largeState3170] 8 largeState1607 = true := by
  decide +kernel

theorem largeImpossible1607 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState1607 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible1608 m) (frontier_cons (largeImpossible2895 m) (frontier_cons (largeImpossible3170 m) frontier_nil))) _ _ largePass1607

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass535 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState545,largeState922,largeState1288,largeState1367,largeState1462] 6 largeState535 = true := by
  decide +kernel

theorem largeImpossible535 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState535 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible545 m) (frontier_cons (largeImpossible922 m) (frontier_cons (largeImpossible1288 m) (frontier_cons (largeImpossible1367 m) (frontier_cons (largeImpossible1462 m) frontier_nil))))) _ _ largePass535

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3667 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState3667 = true := by
  decide +kernel

theorem largeImpossible3667 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3667 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3667

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3665 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3667] 7 largeState3665 = true := by
  decide +kernel

theorem largeImpossible3665 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3665 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3667 m) frontier_nil) _ _ largePass3665

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass534 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState535,largeState1607] 8 largeState534 = true := by
  decide +kernel

theorem largeImpossible534 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState534 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible535 m) (frontier_cons (largeImpossible1607 m) frontier_nil)) _ _ largePass534

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass531 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState534,largeState3665] 10 largeState531 = true := by
  decide +kernel

theorem largeImpossible531 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState531 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible534 m) (frontier_cons (largeImpossible3665 m) frontier_nil)) _ _ largePass531

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3930 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState3930 = true := by
  decide +kernel

theorem largeImpossible3930 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3930 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass3930

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4063 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState4063 = true := by
  decide +kernel

theorem largeImpossible4063 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4063 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass4063

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3924 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3930] 9 largeState3924 = true := by
  decide +kernel

theorem largeImpossible3924 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3924 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3930 m) frontier_nil) _ _ largePass3924

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3923 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3924,largeState4063] 10 largeState3923 = true := by
  decide +kernel

theorem largeImpossible3923 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3923 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3924 m) (frontier_cons (largeImpossible4063 m) frontier_nil)) _ _ largePass3923

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass3913 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState3923] 10 largeState3913 = true := by
  decide +kernel

theorem largeImpossible3913 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState3913 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible3923 m) frontier_nil) _ _ largePass3913

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass525 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState531,largeState3913] 8 largeState525 = true := by
  decide +kernel

theorem largeImpossible525 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState525 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible531 m) (frontier_cons (largeImpossible3913 m) frontier_nil)) _ _ largePass525

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4336 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState4336 = true := by
  decide +kernel

theorem largeImpossible4336 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4336 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass4336

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4327 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4336] 9 largeState4327 = true := by
  decide +kernel

theorem largeImpossible4327 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4327 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4336 m) frontier_nil) _ _ largePass4327

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4322 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4327] 9 largeState4322 = true := by
  decide +kernel

theorem largeImpossible4322 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4322 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4327 m) frontier_nil) _ _ largePass4322

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass368 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState422] 8 largeState368 = true := by
  decide +kernel

theorem largeImpossible368 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState368 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible422 m) frontier_nil) _ _ largePass368

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass520 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState525,largeState4322] 7 largeState520 = true := by
  decide +kernel

theorem largeImpossible520 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState520 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible525 m) (frontier_cons (largeImpossible4322 m) frontier_nil)) _ _ largePass520

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4623 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState4623 = true := by
  decide +kernel

theorem largeImpossible4623 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4623 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass4623

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass367 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState368,largeState520] 6 largeState367 = true := by
  decide +kernel

theorem largeImpossible367 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState367 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible368 m) (frontier_cons (largeImpossible520 m) frontier_nil)) _ _ largePass367

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4622 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4623] 6 largeState4622 = true := by
  decide +kernel

theorem largeImpossible4622 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4622 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4623 m) frontier_nil) _ _ largePass4622

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4790 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState4790 = true := by
  decide +kernel

theorem largeImpossible4790 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4790 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass4790

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass300 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState300 = true := by
  decide +kernel

theorem largeImpossible300 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState300 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass300

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass150 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState155] 6 largeState150 = true := by
  decide +kernel

theorem largeImpossible150 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState150 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible155 m) frontier_nil) _ _ largePass150

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4971 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState4971 = true := by
  decide +kernel

theorem largeImpossible4971 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4971 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass4971

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4947 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4971] 8 largeState4947 = true := by
  decide +kernel

theorem largeImpossible4947 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4947 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4971 m) frontier_nil) _ _ largePass4947

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5214 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 11 largeState5214 = true := by
  decide +kernel

theorem largeImpossible5214 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5214 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5214

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5367 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState5367 = true := by
  decide +kernel

theorem largeImpossible5367 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5367 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5367

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5324 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState5367] 9 largeState5324 = true := by
  decide +kernel

theorem largeImpossible5324 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5324 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible5367 m) frontier_nil) _ _ largePass5324

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5300 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState5324] 9 largeState5300 = true := by
  decide +kernel

theorem largeImpossible5300 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5300 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible5324 m) frontier_nil) _ _ largePass5300

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5520 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState5520 = true := by
  decide +kernel

theorem largeImpossible5520 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5520 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5520

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5636 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState5636 = true := by
  decide +kernel

theorem largeImpossible5636 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5636 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5636

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5614 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState5636] 7 largeState5614 = true := by
  decide +kernel

theorem largeImpossible5614 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5614 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible5636 m) frontier_nil) _ _ largePass5614

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5114 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState5114 = true := by
  decide +kernel

theorem largeImpossible5114 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5114 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5114

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5778 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState5778 = true := by
  decide +kernel

theorem largeImpossible5778 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5778 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5778

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5613 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState5614] 6 largeState5613 = true := by
  decide +kernel

theorem largeImpossible5613 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5613 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible5614 m) frontier_nil) _ _ largePass5613

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4907 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4947] 7 largeState4907 = true := by
  decide +kernel

theorem largeImpossible4907 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4907 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4947 m) frontier_nil) _ _ largePass4907

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5200 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState5214,largeState5300,largeState5520] 6 largeState5200 = true := by
  decide +kernel

theorem largeImpossible5200 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5200 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible5214 m) (frontier_cons (largeImpossible5300 m) (frontier_cons (largeImpossible5520 m) frontier_nil))) _ _ largePass5200

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5891 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState5891 = true := by
  decide +kernel

theorem largeImpossible5891 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5891 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5891

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass5957 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState5957 = true := by
  decide +kernel

theorem largeImpossible5957 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState5957 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass5957

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6018 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState6018 = true := by
  decide +kernel

theorem largeImpossible6018 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6018 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6018

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass4905 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState4907,largeState5114,largeState5200,largeState5613,largeState5778] 6 largeState4905 = true := by
  decide +kernel

theorem largeImpossible4905 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState4905 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible4907 m) (frontier_cons (largeImpossible5114 m) (frontier_cons (largeImpossible5200 m) (frontier_cons (largeImpossible5613 m) (frontier_cons (largeImpossible5778 m) frontier_nil))))) _ _ largePass4905

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass142 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState150,largeState300,largeState367,largeState4622,largeState4790,largeState4905,largeState5891,largeState5957,largeState6018] 7 largeState142 = true := by
  decide +kernel

theorem largeImpossible142 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState142 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible150 m) (frontier_cons (largeImpossible300 m) (frontier_cons (largeImpossible367 m) (frontier_cons (largeImpossible4622 m) (frontier_cons (largeImpossible4790 m) (frontier_cons (largeImpossible4905 m) (frontier_cons (largeImpossible5891 m) (frontier_cons (largeImpossible5957 m) (frontier_cons (largeImpossible6018 m) frontier_nil))))))))) _ _ largePass142

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass141 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState142] 10 largeState141 = true := by
  decide +kernel

theorem largeImpossible141 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState141 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible142 m) frontier_nil) _ _ largePass141

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6349 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 5 largeState6349 = true := by
  decide +kernel

theorem largeImpossible6349 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6349 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6349

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6530 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState6530 = true := by
  decide +kernel

theorem largeImpossible6530 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6530 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6530

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6422 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState6422 = true := by
  decide +kernel

theorem largeImpossible6422 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6422 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6422

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6622 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState6622 = true := by
  decide +kernel

theorem largeImpossible6622 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6622 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6622

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6421 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6422,largeState6530] 7 largeState6421 = true := by
  decide +kernel

theorem largeImpossible6421 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6421 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6422 m) (frontier_cons (largeImpossible6530 m) frontier_nil)) _ _ largePass6421

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6320 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6349] 7 largeState6320 = true := by
  decide +kernel

theorem largeImpossible6320 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6320 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6349 m) frontier_nil) _ _ largePass6320

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6747 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 6 largeState6747 = true := by
  decide +kernel

theorem largeImpossible6747 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6747 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6747

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6271 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 5 largeState6271 = true := by
  decide +kernel

theorem largeImpossible6271 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6271 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6271

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6621 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6622] 6 largeState6621 = true := by
  decide +kernel

theorem largeImpossible6621 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6621 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6622 m) frontier_nil) _ _ largePass6621

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6853 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState6853 = true := by
  decide +kernel

theorem largeImpossible6853 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6853 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6853

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6951 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState6951 = true := by
  decide +kernel

theorem largeImpossible6951 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6951 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass6951

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7068 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState7068 = true := by
  decide +kernel

theorem largeImpossible7068 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7068 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7068

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7067 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7068] 9 largeState7067 = true := by
  decide +kernel

theorem largeImpossible7067 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7067 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7068 m) frontier_nil) _ _ largePass7067

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6851 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6853,largeState6951] 8 largeState6851 = true := by
  decide +kernel

theorem largeImpossible6851 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6851 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6853 m) (frontier_cons (largeImpossible6951 m) frontier_nil)) _ _ largePass6851

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7231 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState7231 = true := by
  decide +kernel

theorem largeImpossible7231 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7231 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7231

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6228 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6271,largeState6320,largeState6421,largeState6621,largeState6747] 7 largeState6228 = true := by
  decide +kernel

theorem largeImpossible6228 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6228 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6271 m) (frontier_cons (largeImpossible6320 m) (frontier_cons (largeImpossible6421 m) (frontier_cons (largeImpossible6621 m) (frontier_cons (largeImpossible6747 m) frontier_nil))))) _ _ largePass6228

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6849 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6851,largeState7067,largeState7231] 8 largeState6849 = true := by
  decide +kernel

theorem largeImpossible6849 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6849 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6851 m) (frontier_cons (largeImpossible7067 m) (frontier_cons (largeImpossible7231 m) frontier_nil))) _ _ largePass6849

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6218 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6228,largeState6849] 6 largeState6218 = true := by
  decide +kernel

theorem largeImpossible6218 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6218 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6228 m) (frontier_cons (largeImpossible6849 m) frontier_nil)) _ _ largePass6218

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7403 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState7403 = true := by
  decide +kernel

theorem largeImpossible7403 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7403 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7403

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass6216 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState6218,largeState7403] 9 largeState6216 = true := by
  decide +kernel

theorem largeImpossible6216 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState6216 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible6218 m) (frontier_cons (largeImpossible7403 m) frontier_nil)) _ _ largePass6216

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7682 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState7682 = true := by
  decide +kernel

theorem largeImpossible7682 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7682 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7682

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7589 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState7589 = true := by
  decide +kernel

theorem largeImpossible7589 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7589 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7589

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7848 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState7848 = true := by
  decide +kernel

theorem largeImpossible7848 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7848 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass7848

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8042 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState8042 = true := by
  decide +kernel

theorem largeImpossible8042 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8042 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8042

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7997 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8042] 7 largeState7997 = true := by
  decide +kernel

theorem largeImpossible7997 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7997 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8042 m) frontier_nil) _ _ largePass7997

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8176 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState8176 = true := by
  decide +kernel

theorem largeImpossible8176 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8176 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8176

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7845 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7848] 8 largeState7845 = true := by
  decide +kernel

theorem largeImpossible7845 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7845 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7848 m) frontier_nil) _ _ largePass7845

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7995 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7997,largeState8176] 9 largeState7995 = true := by
  decide +kernel

theorem largeImpossible7995 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7995 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7997 m) (frontier_cons (largeImpossible8176 m) frontier_nil)) _ _ largePass7995

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7842 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7845,largeState7995] 9 largeState7842 = true := by
  decide +kernel

theorem largeImpossible7842 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7842 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7845 m) (frontier_cons (largeImpossible7995 m) frontier_nil)) _ _ largePass7842

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7581 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7589,largeState7682,largeState7842] 10 largeState7581 = true := by
  decide +kernel

theorem largeImpossible7581 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7581 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7589 m) (frontier_cons (largeImpossible7682 m) (frontier_cons (largeImpossible7842 m) frontier_nil))) _ _ largePass7581

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8391 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState8391 = true := by
  decide +kernel

theorem largeImpossible8391 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8391 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8391

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8385 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8391] 10 largeState8385 = true := by
  decide +kernel

theorem largeImpossible8385 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8385 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8391 m) frontier_nil) _ _ largePass8385

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8558 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState8558 = true := by
  decide +kernel

theorem largeImpossible8558 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8558 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8558

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7577 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7581,largeState8385,largeState8558] 10 largeState7577 = true := by
  decide +kernel

theorem largeImpossible7577 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7577 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7581 m) (frontier_cons (largeImpossible8385 m) (frontier_cons (largeImpossible8558 m) frontier_nil))) _ _ largePass7577

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8788 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState8788 = true := by
  decide +kernel

theorem largeImpossible8788 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8788 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8788

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8718 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 11 largeState8718 = true := by
  decide +kernel

theorem largeImpossible8718 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8718 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8718

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8996 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState8996 = true := by
  decide +kernel

theorem largeImpossible8996 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8996 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass8996

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8711 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8718,largeState8788] 10 largeState8711 = true := by
  decide +kernel

theorem largeImpossible8711 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8711 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8718 m) (frontier_cons (largeImpossible8788 m) frontier_nil)) _ _ largePass8711

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9142 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState9142 = true := by
  decide +kernel

theorem largeImpossible9142 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9142 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9142

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9241 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState9241 = true := by
  decide +kernel

theorem largeImpossible9241 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9241 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9241

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9320 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 7 largeState9320 = true := by
  decide +kernel

theorem largeImpossible9320 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9320 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9320

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9101 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState9142,largeState9241] 7 largeState9101 = true := by
  decide +kernel

theorem largeImpossible9101 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9101 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible9142 m) (frontier_cons (largeImpossible9241 m) frontier_nil)) _ _ largePass9101

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9098 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState9101,largeState9320] 8 largeState9098 = true := by
  decide +kernel

theorem largeImpossible9098 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9098 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible9101 m) (frontier_cons (largeImpossible9320 m) frontier_nil)) _ _ largePass9098

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9561 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState9561 = true := by
  decide +kernel

theorem largeImpossible9561 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9561 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9561

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9648 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 9 largeState9648 = true := by
  decide +kernel

theorem largeImpossible9648 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9648 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9648

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9521 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState9561,largeState9648] 10 largeState9521 = true := by
  decide +kernel

theorem largeImpossible9521 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9521 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible9561 m) (frontier_cons (largeImpossible9648 m) frontier_nil)) _ _ largePass9521

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8709 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8711,largeState8996] 11 largeState8709 = true := by
  decide +kernel

theorem largeImpossible8709 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8709 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8711 m) (frontier_cons (largeImpossible8996 m) frontier_nil)) _ _ largePass8709

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8708 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8709,largeState9098,largeState9521] 11 largeState8708 = true := by
  decide +kernel

theorem largeImpossible8708 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8708 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8709 m) (frontier_cons (largeImpossible9098 m) (frontier_cons (largeImpossible9521 m) frontier_nil))) _ _ largePass8708

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass9806 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 8 largeState9806 = true := by
  decide +kernel

theorem largeImpossible9806 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState9806 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass9806

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8706 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8708,largeState9806] 10 largeState8706 = true := by
  decide +kernel

theorem largeImpossible8706 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8706 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8708 m) (frontier_cons (largeImpossible9806 m) frontier_nil)) _ _ largePass8706

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass8705 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState8706] 8 largeState8705 = true := by
  decide +kernel

theorem largeImpossible8705 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState8705 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible8706 m) frontier_nil) _ _ largePass8705

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7576 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7577] 7 largeState7576 = true := by
  decide +kernel

theorem largeImpossible7576 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7576 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7577 m) frontier_nil) _ _ largePass7576

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass7575 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState7576,largeState8705] 8 largeState7575 = true := by
  decide +kernel

theorem largeImpossible7575 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState7575 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible7576 m) (frontier_cons (largeImpossible8705 m) frontier_nil)) _ _ largePass7575

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass46 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState46 = true := by
  decide +kernel

theorem largeImpossible46 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState46 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass46

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass41 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState46,largeState141,largeState6216,largeState7575] 10 largeState41 = true := by
  decide +kernel

theorem largeImpossible41 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState41 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible46 m) (frontier_cons (largeImpossible141 m) (frontier_cons (largeImpossible6216 m) (frontier_cons (largeImpossible7575 m) frontier_nil)))) _ _ largePass41

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass10138 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState10138 = true := by
  decide +kernel

theorem largeImpossible10138 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState10138 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass10138

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass34 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState41] 8 largeState34 = true := by
  decide +kernel

theorem largeImpossible34 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState34 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible41 m) frontier_nil) _ _ largePass34

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass10258 : traverse largeWindow Phantom65537.h2DivisorCandidates [] 10 largeState10258 = true := by
  decide +kernel

theorem largeImpossible10258 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState10258 :=
  traverse_sound m Phantom65537.h2DivisorCandidates frontier_nil _ _ largePass10258

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem largePass0 : traverse largeWindow Phantom65537.h2DivisorCandidates [largeState34,largeState10138,largeState10258] 10 largeState0 = true := by
  decide +kernel

theorem largeImpossible0 {I} (m : Model largeWindow I) : ¬ StateHolds I largeState0 :=
  traverse_sound m Phantom65537.h2DivisorCandidates (frontier_cons (largeImpossible34 m) (frontier_cons (largeImpossible10138 m) (frontier_cons (largeImpossible10258 m) frontier_nil))) _ _ largePass0

end W115Phantom
#print axioms W115Phantom.largeImpossible0
