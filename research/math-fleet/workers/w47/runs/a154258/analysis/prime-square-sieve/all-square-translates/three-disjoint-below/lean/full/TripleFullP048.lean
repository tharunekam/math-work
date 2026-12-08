import AllSquareTriples
import TripleFullP000
import TripleFullP024
import TripleFullP001
import TripleFullP002
import TripleFullP039
import TripleFullP017
import TripleFullP015
import TripleFullP020
import TripleFullP029
import TripleFullP003
import TripleFullP016
import TripleFullP018
import TripleFullP005
import TripleFullP030
import TripleFullP010
import TripleFullP004
import TripleFullP012
import TripleFullP008
import TripleFullP025
import TripleFullP009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p165667 : Nat.Prime 165667 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,27611])
    ⟨p2,p3,p27611,True.intro⟩ (by decide +kernel)

theorem p165817 : Nat.Prime 165817 :=
  prime_packet (g:=15) (width:=19) (qs:=[2,2,2,3,3,7,7,47])
    ⟨p2,p2,p2,p3,p3,p7,p7,p47,True.intro⟩ (by decide +kernel)

theorem p165833 : Nat.Prime 165833 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,19,1091])
    ⟨p2,p2,p2,p19,p1091,True.intro⟩ (by decide +kernel)

theorem p166189 : Nat.Prime 166189 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,11,1259])
    ⟨p2,p2,p3,p11,p1259,True.intro⟩ (by decide +kernel)

theorem p166487 : Nat.Prime 166487 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,83243])
    ⟨p2,p83243,True.intro⟩ (by decide +kernel)

theorem p166571 : Nat.Prime 166571 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,16657])
    ⟨p2,p5,p16657,True.intro⟩ (by decide +kernel)

theorem p166597 : Nat.Prime 166597 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,13883])
    ⟨p2,p2,p3,p13883,True.intro⟩ (by decide +kernel)

theorem p167159 : Nat.Prime 167159 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,83579])
    ⟨p2,p83579,True.intro⟩ (by decide +kernel)

theorem p167177 : Nat.Prime 167177 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,20897])
    ⟨p2,p2,p2,p20897,True.intro⟩ (by decide +kernel)

theorem p167221 : Nat.Prime 167221 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,5,929])
    ⟨p2,p2,p3,p3,p5,p929,True.intro⟩ (by decide +kernel)

theorem p167777 : Nat.Prime 167777 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,7,7,107])
    ⟨p2,p2,p2,p2,p2,p7,p7,p107,True.intro⟩ (by decide +kernel)

theorem p167801 : Nat.Prime 167801 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,5,839])
    ⟨p2,p2,p2,p5,p5,p839,True.intro⟩ (by decide +kernel)

theorem p168151 : Nat.Prime 168151 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5,19,59])
    ⟨p2,p3,p5,p5,p19,p59,True.intro⟩ (by decide +kernel)

theorem p168269 : Nat.Prime 168269 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,23,31,59])
    ⟨p2,p2,p23,p31,p59,True.intro⟩ (by decide +kernel)

theorem p168629 : Nat.Prime 168629 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,42157])
    ⟨p2,p2,p42157,True.intro⟩ (by decide +kernel)

theorem p169049 : Nat.Prime 169049 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,11,17,113])
    ⟨p2,p2,p2,p11,p17,p113,True.intro⟩ (by decide +kernel)

theorem p169111 : Nat.Prime 169111 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,1879])
    ⟨p2,p3,p3,p5,p1879,True.intro⟩ (by decide +kernel)

theorem p169691 : Nat.Prime 169691 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,71,239])
    ⟨p2,p5,p71,p239,True.intro⟩ (by decide +kernel)

theorem p169789 : Nat.Prime 169789 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,14149])
    ⟨p2,p2,p3,p14149,True.intro⟩ (by decide +kernel)

theorem p169843 : Nat.Prime 169843 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,28307])
    ⟨p2,p3,p28307,True.intro⟩ (by decide +kernel)

theorem p169891 : Nat.Prime 169891 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,7,809])
    ⟨p2,p3,p5,p7,p809,True.intro⟩ (by decide +kernel)

theorem p169909 : Nat.Prime 169909 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,14159])
    ⟨p2,p2,p3,p14159,True.intro⟩ (by decide +kernel)

theorem p169987 : Nat.Prime 169987 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,41,691])
    ⟨p2,p3,p41,p691,True.intro⟩ (by decide +kernel)

theorem p170837 : Nat.Prime 170837 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,42709])
    ⟨p2,p2,p42709,True.intro⟩ (by decide +kernel)

theorem p170957 : Nat.Prime 170957 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,79,541])
    ⟨p2,p2,p79,p541,True.intro⟩ (by decide +kernel)

theorem p171043 : Nat.Prime 171043 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,29,983])
    ⟨p2,p3,p29,p983,True.intro⟩ (by decide +kernel)

theorem p171253 : Nat.Prime 171253 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,67,71])
    ⟨p2,p2,p3,p3,p67,p71,True.intro⟩ (by decide +kernel)

theorem p171473 : Nat.Prime 171473 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,7,1531])
    ⟨p2,p2,p2,p2,p7,p1531,True.intro⟩ (by decide +kernel)

theorem p171517 : Nat.Prime 171517 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,14293])
    ⟨p2,p2,p3,p14293,True.intro⟩ (by decide +kernel)

theorem p171671 : Nat.Prime 171671 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,17167])
    ⟨p2,p5,p17167,True.intro⟩ (by decide +kernel)

theorem p171697 : Nat.Prime 171697 :=
  prime_packet (g:=15) (width:=19) (qs:=[2,2,2,2,3,7,7,73])
    ⟨p2,p2,p2,p2,p3,p7,p7,p73,True.intro⟩ (by decide +kernel)

theorem p171823 : Nat.Prime 171823 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,7,4091])
    ⟨p2,p3,p7,p4091,True.intro⟩ (by decide +kernel)

theorem p171827 : Nat.Prime 171827 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,53,1621])
    ⟨p2,p53,p1621,True.intro⟩ (by decide +kernel)

theorem p171869 : Nat.Prime 171869 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,42967])
    ⟨p2,p2,p42967,True.intro⟩ (by decide +kernel)

theorem p171923 : Nat.Prime 171923 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,67,1283])
    ⟨p2,p67,p1283,True.intro⟩ (by decide +kernel)

theorem p172147 : Nat.Prime 172147 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,13,2207])
    ⟨p2,p3,p13,p2207,True.intro⟩ (by decide +kernel)

theorem p172181 : Nat.Prime 172181 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,8609])
    ⟨p2,p2,p5,p8609,True.intro⟩ (by decide +kernel)

theorem p172243 : Nat.Prime 172243 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,7,1367])
    ⟨p2,p3,p3,p7,p1367,True.intro⟩ (by decide +kernel)

theorem p172279 : Nat.Prime 172279 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,17,563])
    ⟨p2,p3,p3,p17,p563,True.intro⟩ (by decide +kernel)

theorem p172399 : Nat.Prime 172399 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,59,487])
    ⟨p2,p3,p59,p487,True.intro⟩ (by decide +kernel)

theorem p173219 : Nat.Prime 173219 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,257,337])
    ⟨p2,p257,p337,True.intro⟩ (by decide +kernel)

theorem p173549 : Nat.Prime 173549 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,43,1009])
    ⟨p2,p2,p43,p1009,True.intro⟩ (by decide +kernel)

theorem p173699 : Nat.Prime 173699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,19,653])
    ⟨p2,p7,p19,p653,True.intro⟩ (by decide +kernel)

theorem p173807 : Nat.Prime 173807 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,43,43,47])
    ⟨p2,p43,p43,p47,True.intro⟩ (by decide +kernel)

theorem p174017 : Nat.Prime 174017 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2719])
    ⟨p2,p2,p2,p2,p2,p2,p2719,True.intro⟩ (by decide +kernel)

theorem p174067 : Nat.Prime 174067 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,67,433])
    ⟨p2,p3,p67,p433,True.intro⟩ (by decide +kernel)

theorem p174071 : Nat.Prime 174071 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,13,13,103])
    ⟨p2,p5,p13,p13,p103,True.intro⟩ (by decide +kernel)

theorem p174101 : Nat.Prime 174101 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,1741])
    ⟨p2,p2,p5,p5,p1741,True.intro⟩ (by decide +kernel)

theorem p174989 : Nat.Prime 174989 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,41,97])
    ⟨p2,p2,p11,p41,p97,True.intro⟩ (by decide +kernel)

theorem p175141 : Nat.Prime 175141 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,5,7,139])
    ⟨p2,p2,p3,p3,p5,p7,p139,True.intro⟩ (by decide +kernel)

theorem p175303 : Nat.Prime 175303 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,9739])
    ⟨p2,p3,p3,p9739,True.intro⟩ (by decide +kernel)

theorem p175753 : Nat.Prime 175753 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,2441])
    ⟨p2,p2,p2,p3,p3,p2441,True.intro⟩ (by decide +kernel)

theorem p175963 : Nat.Prime 175963 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,29327])
    ⟨p2,p3,p29327,True.intro⟩ (by decide +kernel)

theorem p175979 : Nat.Prime 175979 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,19,421])
    ⟨p2,p11,p19,p421,True.intro⟩ (by decide +kernel)

theorem p176153 : Nat.Prime 176153 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,97,227])
    ⟨p2,p2,p2,p97,p227,True.intro⟩ (by decide +kernel)

theorem p176557 : Nat.Prime 176557 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,14713])
    ⟨p2,p2,p3,p14713,True.intro⟩ (by decide +kernel)

theorem p176713 : Nat.Prime 176713 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,37,199])
    ⟨p2,p2,p2,p3,p37,p199,True.intro⟩ (by decide +kernel)

theorem p176983 : Nat.Prime 176983 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,13,2269])
    ⟨p2,p3,p13,p2269,True.intro⟩ (by decide +kernel)

theorem p177011 : Nat.Prime 177011 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,31,571])
    ⟨p2,p5,p31,p571,True.intro⟩ (by decide +kernel)

theorem p177113 : Nat.Prime 177113 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,13,13,131])
    ⟨p2,p2,p2,p13,p13,p131,True.intro⟩ (by decide +kernel)

theorem p177209 : Nat.Prime 177209 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,17,1303])
    ⟨p2,p2,p2,p17,p1303,True.intro⟩ (by decide +kernel)

theorem p177239 : Nat.Prime 177239 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,23,3853])
    ⟨p2,p23,p3853,True.intro⟩ (by decide +kernel)

theorem p177323 : Nat.Prime 177323 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,88661])
    ⟨p2,p88661,True.intro⟩ (by decide +kernel)

theorem p177427 : Nat.Prime 177427 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,9857])
    ⟨p2,p3,p3,p9857,True.intro⟩ (by decide +kernel)

theorem p177467 : Nat.Prime 177467 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,89,997])
    ⟨p2,p89,p997,True.intro⟩ (by decide +kernel)

theorem p177511 : Nat.Prime 177511 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,61,97])
    ⟨p2,p3,p5,p61,p97,True.intro⟩ (by decide +kernel)

theorem p177539 : Nat.Prime 177539 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,29,3061])
    ⟨p2,p29,p3061,True.intro⟩ (by decide +kernel)

theorem p177601 : Nat.Prime 177601 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,2,2,3,5,5,37])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p5,p37,True.intro⟩ (by decide +kernel)

theorem p177841 : Nat.Prime 177841 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,3,5,13,19])
    ⟨p2,p2,p2,p2,p3,p3,p5,p13,p19,True.intro⟩ (by decide +kernel)

theorem p177887 : Nat.Prime 177887 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,29,3067])
    ⟨p2,p29,p3067,True.intro⟩ (by decide +kernel)

theorem p178397 : Nat.Prime 178397 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,103,433])
    ⟨p2,p2,p103,p433,True.intro⟩ (by decide +kernel)

theorem p178447 : Nat.Prime 178447 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,29741])
    ⟨p2,p3,p29741,True.intro⟩ (by decide +kernel)

theorem p178481 : Nat.Prime 178481 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,23,97])
    ⟨p2,p2,p2,p2,p5,p23,p97,True.intro⟩ (by decide +kernel)

theorem p178601 : Nat.Prime 178601 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,5,19,47])
    ⟨p2,p2,p2,p5,p5,p19,p47,True.intro⟩ (by decide +kernel)

theorem p178639 : Nat.Prime 178639 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,19,1567])
    ⟨p2,p3,p19,p1567,True.intro⟩ (by decide +kernel)

theorem p179099 : Nat.Prime 179099 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,149,601])
    ⟨p2,p149,p601,True.intro⟩ (by decide +kernel)

theorem p179143 : Nat.Prime 179143 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,73,409])
    ⟨p2,p3,p73,p409,True.intro⟩ (by decide +kernel)

theorem p179351 : Nat.Prime 179351 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,5,17,211])
    ⟨p2,p5,p5,p17,p211,True.intro⟩ (by decide +kernel)

theorem p179357 : Nat.Prime 179357 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,44839])
    ⟨p2,p2,p44839,True.intro⟩ (by decide +kernel)

theorem p179453 : Nat.Prime 179453 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,13,17,29])
    ⟨p2,p2,p7,p13,p17,p29,True.intro⟩ (by decide +kernel)

theorem p179581 : Nat.Prime 179581 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,3,5,41,73])
    ⟨p2,p2,p3,p5,p41,p73,True.intro⟩ (by decide +kernel)

theorem p179957 : Nat.Prime 179957 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,6427])
    ⟨p2,p2,p7,p6427,True.intro⟩ (by decide +kernel)

theorem p180419 : Nat.Prime 180419 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,7,7,263])
    ⟨p2,p7,p7,p7,p263,True.intro⟩ (by decide +kernel)

theorem p180491 : Nat.Prime 180491 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,18049])
    ⟨p2,p5,p18049,True.intro⟩ (by decide +kernel)

theorem p180547 : Nat.Prime 180547 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,30091])
    ⟨p2,p3,p30091,True.intro⟩ (by decide +kernel)

theorem p180701 : Nat.Prime 180701 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,13,139])
    ⟨p2,p2,p5,p5,p13,p139,True.intro⟩ (by decide +kernel)

theorem p180797 : Nat.Prime 180797 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,7,11,587])
    ⟨p2,p2,p7,p11,p587,True.intro⟩ (by decide +kernel)

theorem p180799 : Nat.Prime 180799 :=
  prime_packet (g:=21) (width:=19) (qs:=[2,3,30133])
    ⟨p2,p3,p30133,True.intro⟩ (by decide +kernel)

theorem p181039 : Nat.Prime 181039 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,11,13,211])
    ⟨p2,p3,p11,p13,p211,True.intro⟩ (by decide +kernel)

theorem p181213 : Nat.Prime 181213 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,15101])
    ⟨p2,p2,p3,p15101,True.intro⟩ (by decide +kernel)

theorem p181513 : Nat.Prime 181513 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,2521])
    ⟨p2,p2,p2,p3,p3,p2521,True.intro⟩ (by decide +kernel)

theorem p181711 : Nat.Prime 181711 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,5,673])
    ⟨p2,p3,p3,p3,p5,p673,True.intro⟩ (by decide +kernel)

theorem p181721 : Nat.Prime 181721 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,5,7,11,59])
    ⟨p2,p2,p2,p5,p7,p11,p59,True.intro⟩ (by decide +kernel)

theorem p181919 : Nat.Prime 181919 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,11,8269])
    ⟨p2,p11,p8269,True.intro⟩ (by decide +kernel)

theorem p182027 : Nat.Prime 182027 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,7001])
    ⟨p2,p13,p7001,True.intro⟩ (by decide +kernel)

theorem p182041 : Nat.Prime 182041 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,3,5,37,41])
    ⟨p2,p2,p2,p3,p5,p37,p41,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
