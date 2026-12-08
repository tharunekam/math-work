import AllSquareTriples
import TripleFullP000
import TripleFullP073
import TripleFullP013
import TripleFullP008
import TripleFullP003
import TripleFullP002
import TripleFullP063
import TripleFullP054
import TripleFullP001
import TripleFullP016
import TripleFullP059
import TripleFullP056
import TripleFullP082
import TripleFullP085
import TripleFullP004
import TripleFullP066
import TripleFullP034
import TripleFullP012
import TripleFullP097
import TripleFullP020
import TripleFullP005
import TripleFullP042
import TripleFullP043
import TripleFullP075
import TripleFullP074
import TripleFullP068
import TripleFullP026
import TripleFullP083
import TripleFullP009
import TripleFullP079
import TripleFullP011
import TripleFullP072
import TripleFullP028
import TripleFullP030
import TripleFullP089
import TripleFullP080
import TripleFullP031
import TripleFullP007
import TripleFullP058
import TripleFullP017
import TripleFullP010
import TripleFullP041
import TripleFullP038
import TripleFullP076
import TripleFullP053
import TripleFullP081
import TripleFullP045
import TripleFullP021
import TripleFullP070
import TripleFullP057
import TripleFullP067
import TripleFullP065
import TripleFullP092
import TripleFullP090

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p64500701 : Nat.Prime 64500701 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,5,11,191,307])
    ⟨p2,p2,p5,p5,p11,p191,p307,True.intro⟩ (by decide +kernel)

theorem p64528843 : Nat.Prime 64528843 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,7,1536401])
    ⟨p2,p3,p7,p1536401,True.intro⟩ (by decide +kernel)

theorem p64585643 : Nat.Prime 64585643 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,11,257,11423])
    ⟨p2,p11,p257,p11423,True.intro⟩ (by decide +kernel)

theorem p64609799 : Nat.Prime 64609799 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,11,463,6343])
    ⟨p2,p11,p463,p6343,True.intro⟩ (by decide +kernel)

theorem p64925089 : Nat.Prime 64925089 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,2,2,2,2,3,347,1949])
    ⟨p2,p2,p2,p2,p2,p3,p347,p1949,True.intro⟩ (by decide +kernel)

theorem p65087359 : Nat.Prime 65087359 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,3,7,1549699])
    ⟨p2,p3,p7,p1549699,True.intro⟩ (by decide +kernel)

theorem p65240897 : Nat.Prime 65240897 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,2,7,107,1361])
    ⟨p2,p2,p2,p2,p2,p2,p7,p107,p1361,True.intro⟩ (by decide +kernel)

theorem p65390869 : Nat.Prime 65390869 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,3,605471])
    ⟨p2,p2,p3,p3,p3,p605471,True.intro⟩ (by decide +kernel)

theorem p65418347 : Nat.Prime 65418347 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,7,17,274867])
    ⟨p2,p7,p17,p274867,True.intro⟩ (by decide +kernel)

theorem p65754499 : Nat.Prime 65754499 :=
  prime_packet (g:=10) (width:=27) (qs:=[2,3,733,14951])
    ⟨p2,p3,p733,p14951,True.intro⟩ (by decide +kernel)

theorem p65844949 : Nat.Prime 65844949 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,3,13,422083])
    ⟨p2,p2,p3,p13,p422083,True.intro⟩ (by decide +kernel)

theorem p65886773 : Nat.Prime 65886773 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,7,7,336157])
    ⟨p2,p2,p7,p7,p336157,True.intro⟩ (by decide +kernel)

theorem p65937299 : Nat.Prime 65937299 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,7,4709807])
    ⟨p2,p7,p4709807,True.intro⟩ (by decide +kernel)

theorem p65981171 : Nat.Prime 65981171 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,5,6598117])
    ⟨p2,p5,p6598117,True.intro⟩ (by decide +kernel)

theorem p66033371 : Nat.Prime 66033371 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,5,13,13,41,953])
    ⟨p2,p5,p13,p13,p41,p953,True.intro⟩ (by decide +kernel)

theorem p66047981 : Nat.Prime 66047981 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,31,307,347])
    ⟨p2,p2,p5,p31,p307,p347,True.intro⟩ (by decide +kernel)

theorem p66164801 : Nat.Prime 66164801 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,2,5,5,13,3181])
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p13,p3181,True.intro⟩ (by decide +kernel)

theorem p66374197 : Nat.Prime 66374197 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,7,790169])
    ⟨p2,p2,p3,p7,p790169,True.intro⟩ (by decide +kernel)

theorem p66484133 : Nat.Prime 66484133 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,11,13,47,2473])
    ⟨p2,p2,p11,p13,p47,p2473,True.intro⟩ (by decide +kernel)

theorem p66502493 : Nat.Prime 66502493 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,7,41,53,1093])
    ⟨p2,p2,p7,p41,p53,p1093,True.intro⟩ (by decide +kernel)

theorem p66527459 : Nat.Prime 66527459 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,563,59083])
    ⟨p2,p563,p59083,True.intro⟩ (by decide +kernel)

theorem p66666559 : Nat.Prime 66666559 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,7,7,23,9859])
    ⟨p2,p3,p7,p7,p23,p9859,True.intro⟩ (by decide +kernel)

theorem p66741527 : Nat.Prime 66741527 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,33370763])
    ⟨p2,p33370763,True.intro⟩ (by decide +kernel)

theorem p66749993 : Nat.Prime 66749993 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,397,21017])
    ⟨p2,p2,p2,p397,p21017,True.intro⟩ (by decide +kernel)

theorem p66902827 : Nat.Prime 66902827 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,29,103,3733])
    ⟨p2,p3,p29,p103,p3733,True.intro⟩ (by decide +kernel)

theorem p66961253 : Nat.Prime 66961253 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,151,110863])
    ⟨p2,p2,p151,p110863,True.intro⟩ (by decide +kernel)

theorem p67100773 : Nat.Prime 67100773 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,47,118973])
    ⟨p2,p2,p3,p47,p118973,True.intro⟩ (by decide +kernel)

theorem p67182403 : Nat.Prime 67182403 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,7,17,23,4091])
    ⟨p2,p3,p7,p17,p23,p4091,True.intro⟩ (by decide +kernel)

theorem p67447873 : Nat.Prime 67447873 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,2,2,2,2,2,3,3,19,6163])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p19,p6163,True.intro⟩ (by decide +kernel)

theorem p67521479 : Nat.Prime 67521479 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,19,1776881])
    ⟨p2,p19,p1776881,True.intro⟩ (by decide +kernel)

theorem p67660699 : Nat.Prime 67660699 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,7,1610969])
    ⟨p2,p3,p7,p1610969,True.intro⟩ (by decide +kernel)

theorem p67822493 : Nat.Prime 67822493 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,23,67,11003])
    ⟨p2,p2,p23,p67,p11003,True.intro⟩ (by decide +kernel)

theorem p67941899 : Nat.Prime 67941899 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,33970949])
    ⟨p2,p33970949,True.intro⟩ (by decide +kernel)

theorem p67985117 : Nat.Prime 67985117 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,19,894541])
    ⟨p2,p2,p19,p894541,True.intro⟩ (by decide +kernel)

theorem p68028869 : Nat.Prime 68028869 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,509,33413])
    ⟨p2,p2,p509,p33413,True.intro⟩ (by decide +kernel)

theorem p68131799 : Nat.Prime 68131799 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,7,4866557])
    ⟨p2,p7,p4866557,True.intro⟩ (by decide +kernel)

theorem p68487119 : Nat.Prime 68487119 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,7,17,83,3467])
    ⟨p2,p7,p17,p83,p3467,True.intro⟩ (by decide +kernel)

theorem p68700641 : Nat.Prime 68700641 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,5,61,7039])
    ⟨p2,p2,p2,p2,p2,p5,p61,p7039,True.intro⟩ (by decide +kernel)

theorem p68763083 : Nat.Prime 68763083 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,34381541])
    ⟨p2,p34381541,True.intro⟩ (by decide +kernel)

theorem p68943709 : Nat.Prime 68943709 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,2,3,3,1915103])
    ⟨p2,p2,p3,p3,p1915103,True.intro⟩ (by decide +kernel)

theorem p68951521 : Nat.Prime 68951521 :=
  prime_packet (g:=26) (width:=28) (qs:=[2,2,2,2,2,3,3,3,5,11,1451])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p11,p1451,True.intro⟩ (by decide +kernel)

theorem p69257701 : Nat.Prime 69257701 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,3,5,5,113,227])
    ⟨p2,p2,p3,p3,p3,p5,p5,p113,p227,True.intro⟩ (by decide +kernel)

theorem p69276743 : Nat.Prime 69276743 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,34638371])
    ⟨p2,p34638371,True.intro⟩ (by decide +kernel)

theorem p69277319 : Nat.Prime 69277319 :=
  prime_packet (g:=13) (width:=28) (qs:=[2,11,3148969])
    ⟨p2,p11,p3148969,True.intro⟩ (by decide +kernel)

theorem p69291947 : Nat.Prime 69291947 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3733,9281])
    ⟨p2,p3733,p9281,True.intro⟩ (by decide +kernel)

theorem p69446101 : Nat.Prime 69446101 :=
  prime_packet (g:=10) (width:=28) (qs:=[2,2,3,5,5,83,2789])
    ⟨p2,p2,p3,p5,p5,p83,p2789,True.intro⟩ (by decide +kernel)

theorem p69464357 : Nat.Prime 69464357 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,13,1335853])
    ⟨p2,p2,p13,p1335853,True.intro⟩ (by decide +kernel)

theorem p69476291 : Nat.Prime 69476291 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,5,13,73,7321])
    ⟨p2,p5,p13,p73,p7321,True.intro⟩ (by decide +kernel)

theorem p69605233 : Nat.Prime 69605233 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,2,2,3,1450109])
    ⟨p2,p2,p2,p2,p3,p1450109,True.intro⟩ (by decide +kernel)

theorem p69674819 : Nat.Prime 69674819 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,34837409])
    ⟨p2,p34837409,True.intro⟩ (by decide +kernel)

theorem p69707399 : Nat.Prime 69707399 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,941,37039])
    ⟨p2,p941,p37039,True.intro⟩ (by decide +kernel)

theorem p69832907 : Nat.Prime 69832907 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,11,13,17,53,271])
    ⟨p2,p11,p13,p17,p53,p271,True.intro⟩ (by decide +kernel)

theorem p69891083 : Nat.Prime 69891083 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,19,43,42773])
    ⟨p2,p19,p43,p42773,True.intro⟩ (by decide +kernel)

theorem p69930727 : Nat.Prime 69930727 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,3,11655121])
    ⟨p2,p3,p11655121,True.intro⟩ (by decide +kernel)

theorem p70034999 : Nat.Prime 70034999 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,11,3183409])
    ⟨p2,p11,p3183409,True.intro⟩ (by decide +kernel)

theorem p70142539 : Nat.Prime 70142539 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,11690423])
    ⟨p2,p3,p11690423,True.intro⟩ (by decide +kernel)

theorem p70247743 : Nat.Prime 70247743 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,1867,6271])
    ⟨p2,p3,p1867,p6271,True.intro⟩ (by decide +kernel)

theorem p70273201 : Nat.Prime 70273201 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,2,2,2,3,5,5,157,373])
    ⟨p2,p2,p2,p2,p3,p5,p5,p157,p373,True.intro⟩ (by decide +kernel)

theorem p70554997 : Nat.Prime 70554997 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,3,601,1087])
    ⟨p2,p2,p3,p3,p3,p601,p1087,True.intro⟩ (by decide +kernel)

theorem p71124329 : Nat.Prime 71124329 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,11,17,47543])
    ⟨p2,p2,p2,p11,p17,p47543,True.intro⟩ (by decide +kernel)

theorem p71505971 : Nat.Prime 71505971 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,1307,5471])
    ⟨p2,p5,p1307,p5471,True.intro⟩ (by decide +kernel)

theorem p71567779 : Nat.Prime 71567779 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,31,384773])
    ⟨p2,p3,p31,p384773,True.intro⟩ (by decide +kernel)

theorem p71657161 : Nat.Prime 71657161 :=
  prime_packet (g:=19) (width:=28) (qs:=[2,2,2,3,5,37,16139])
    ⟨p2,p2,p2,p3,p5,p37,p16139,True.intro⟩ (by decide +kernel)

theorem p71747483 : Nat.Prime 71747483 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,35873741])
    ⟨p2,p35873741,True.intro⟩ (by decide +kernel)

theorem p71826619 : Nat.Prime 71826619 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,1427,8389])
    ⟨p2,p3,p1427,p8389,True.intro⟩ (by decide +kernel)

theorem p72162941 : Nat.Prime 72162941 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,5,107,33721])
    ⟨p2,p2,p5,p107,p33721,True.intro⟩ (by decide +kernel)

theorem p72305627 : Nat.Prime 72305627 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,239,331,457])
    ⟨p2,p239,p331,p457,True.intro⟩ (by decide +kernel)

theorem p72827281 : Nat.Prime 72827281 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,2,2,2,3,3,5,101149])
    ⟨p2,p2,p2,p2,p3,p3,p5,p101149,True.intro⟩ (by decide +kernel)

theorem p72903331 : Nat.Prime 72903331 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,3,5,23,41,859])
    ⟨p2,p3,p3,p5,p23,p41,p859,True.intro⟩ (by decide +kernel)

theorem p73014751 : Nat.Prime 73014751 :=
  prime_packet (g:=15) (width:=28) (qs:=[2,3,3,3,5,5,5,29,373])
    ⟨p2,p3,p3,p3,p5,p5,p5,p29,p373,True.intro⟩ (by decide +kernel)

theorem p73219343 : Nat.Prime 73219343 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,7,67,78059])
    ⟨p2,p7,p67,p78059,True.intro⟩ (by decide +kernel)

theorem p73262407 : Nat.Prime 73262407 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,7,23,149,509])
    ⟨p2,p3,p7,p23,p149,p509,True.intro⟩ (by decide +kernel)

theorem p73730269 : Nat.Prime 73730269 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,2048063])
    ⟨p2,p2,p3,p3,p2048063,True.intro⟩ (by decide +kernel)

theorem p73853081 : Nat.Prime 73853081 :=
  prime_packet (g:=21) (width:=28) (qs:=[2,2,2,5,7,263761])
    ⟨p2,p2,p2,p5,p7,p263761,True.intro⟩ (by decide +kernel)

theorem p73859281 : Nat.Prime 73859281 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,2,2,2,3,5,11,101,277])
    ⟨p2,p2,p2,p2,p3,p5,p11,p101,p277,True.intro⟩ (by decide +kernel)

theorem p73894123 : Nat.Prime 73894123 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,3,3,4105229])
    ⟨p2,p3,p3,p4105229,True.intro⟩ (by decide +kernel)

theorem p74234627 : Nat.Prime 74234627 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,59,631,997])
    ⟨p2,p59,p631,p997,True.intro⟩ (by decide +kernel)

theorem p74289053 : Nat.Prime 74289053 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,131,141773])
    ⟨p2,p2,p131,p141773,True.intro⟩ (by decide +kernel)

theorem p74351569 : Nat.Prime 74351569 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,2,2,2,3,1548991])
    ⟨p2,p2,p2,p2,p3,p1548991,True.intro⟩ (by decide +kernel)

theorem p74593333 : Nat.Prime 74593333 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,3,11,37,1697])
    ⟨p2,p2,p3,p3,p3,p11,p37,p1697,True.intro⟩ (by decide +kernel)

theorem p74607493 : Nat.Prime 74607493 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,3,17,23,15901])
    ⟨p2,p2,p3,p17,p23,p15901,True.intro⟩ (by decide +kernel)

theorem p74628461 : Nat.Prime 74628461 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,5,701,5323])
    ⟨p2,p2,p5,p701,p5323,True.intro⟩ (by decide +kernel)

theorem p75053441 : Nat.Prime 75053441 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,2,2,5,7,11,1523])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p7,p11,p1523,True.intro⟩ (by decide +kernel)

theorem p75278543 : Nat.Prime 75278543 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,41,41,22391])
    ⟨p2,p41,p41,p22391,True.intro⟩ (by decide +kernel)

theorem p75327491 : Nat.Prime 75327491 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,7,1076107])
    ⟨p2,p5,p7,p1076107,True.intro⟩ (by decide +kernel)

theorem p75402967 : Nat.Prime 75402967 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,37,339653])
    ⟨p2,p3,p37,p339653,True.intro⟩ (by decide +kernel)

theorem p75456503 : Nat.Prime 75456503 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,11,587,5843])
    ⟨p2,p11,p587,p5843,True.intro⟩ (by decide +kernel)

theorem p75503339 : Nat.Prime 75503339 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,47,803227])
    ⟨p2,p47,p803227,True.intro⟩ (by decide +kernel)

theorem p75521161 : Nat.Prime 75521161 :=
  prime_packet (g:=23) (width:=28) (qs:=[2,2,2,3,3,3,3,5,11,13,163])
    ⟨p2,p2,p2,p3,p3,p3,p3,p5,p11,p13,p163,True.intro⟩ (by decide +kernel)

theorem p75943807 : Nat.Prime 75943807 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,3,53,79,3023])
    ⟨p2,p3,p53,p79,p3023,True.intro⟩ (by decide +kernel)

theorem p75975791 : Nat.Prime 75975791 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,5,11,690689])
    ⟨p2,p5,p11,p690689,True.intro⟩ (by decide +kernel)

theorem p76003159 : Nat.Prime 76003159 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,3,7,11,17,9677])
    ⟨p2,p3,p7,p11,p17,p9677,True.intro⟩ (by decide +kernel)

theorem p76114469 : Nat.Prime 76114469 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,19028617])
    ⟨p2,p2,p19028617,True.intro⟩ (by decide +kernel)

theorem p76124053 : Nat.Prime 76124053 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,2,3,3,1249,1693])
    ⟨p2,p2,p3,p3,p1249,p1693,True.intro⟩ (by decide +kernel)

theorem p76185469 : Nat.Prime 76185469 :=
  prime_packet (g:=7) (width:=28) (qs:=[2,2,3,3,3,705421])
    ⟨p2,p2,p3,p3,p3,p705421,True.intro⟩ (by decide +kernel)

theorem p76607863 : Nat.Prime 76607863 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,12767977])
    ⟨p2,p3,p12767977,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
