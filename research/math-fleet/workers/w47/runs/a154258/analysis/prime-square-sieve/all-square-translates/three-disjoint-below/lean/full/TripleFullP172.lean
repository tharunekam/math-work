import AllSquareTriples
import TripleFullP000
import TripleFullP125
import TripleFullP001
import TripleFullP044
import TripleFullP128
import TripleFullP135
import TripleFullP132
import TripleFullP133
import TripleFullP137
import TripleFullP127
import TripleFullP096
import TripleFullP005
import TripleFullP022
import TripleFullP098
import TripleFullP061
import TripleFullP139
import TripleFullP071
import TripleFullP036
import TripleFullP141
import TripleFullP086
import TripleFullP002
import TripleFullP025
import TripleFullP138
import TripleFullP110
import TripleFullP020
import TripleFullP072
import TripleFullP105
import TripleFullP034
import TripleFullP109
import TripleFullP069
import TripleFullP027
import TripleFullP010
import TripleFullP006
import TripleFullP140
import TripleFullP093
import TripleFullP023
import TripleFullP106
import TripleFullP004
import TripleFullP009
import TripleFullP097
import TripleFullP059
import TripleFullP136
import TripleFullP120
import TripleFullP111
import TripleFullP052
import TripleFullP089
import TripleFullP029
import TripleFullP084
import TripleFullP003
import TripleFullP066
import TripleFullP077
import TripleFullP122
import TripleFullP016
import TripleFullP019
import TripleFullP057
import TripleFullP054
import TripleFullP088
import TripleFullP102
import TripleFullP015
import TripleFullP118
import TripleFullP021
import TripleFullP104
import TripleFullP012
import TripleFullP079
import TripleFullP126
import TripleFullP070
import TripleFullP119
import TripleFullP107
import TripleFullP041
import TripleFullP095
import TripleFullP112
import TripleFullP083
import TripleFullP042
import TripleFullP007
import TripleFullP035
import TripleFullP108
import TripleFullP116
import TripleFullP100
import TripleFullP091

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240211178037 : Nat.Prime 10240211178037 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,3,7,13545252881])
    ⟨p2,p2,p3,p3,p3,p7,p13545252881,True.intro⟩ (by decide +kernel)

theorem p10240211178781 : Nat.Prime 10240211178781 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,11,139,911,122527])
    ⟨p2,p2,p3,p5,p11,p139,p911,p122527,True.intro⟩ (by decide +kernel)

theorem p10240211178959 : Nat.Prime 10240211178959 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,163,31411690733])
    ⟨p2,p163,p31411690733,True.intro⟩ (by decide +kernel)

theorem p10240211179189 : Nat.Prime 10240211179189 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,284450310533])
    ⟨p2,p2,p3,p3,p284450310533,True.intro⟩ (by decide +kernel)

theorem p10240211179213 : Nat.Prime 10240211179213 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,121907275943])
    ⟨p2,p2,p3,p7,p121907275943,True.intro⟩ (by decide +kernel)

theorem p10240211179637 : Nat.Prime 10240211179637 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,150591340877])
    ⟨p2,p2,p17,p150591340877,True.intro⟩ (by decide +kernel)

theorem p10240211179747 : Nat.Prime 10240211179747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568900621097])
    ⟨p2,p3,p3,p568900621097,True.intro⟩ (by decide +kernel)

theorem p10240211180273 : Nat.Prime 10240211180273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,31,20645587057])
    ⟨p2,p2,p2,p2,p31,p20645587057,True.intro⟩ (by decide +kernel)

theorem p10240211180351 : Nat.Prime 10240211180351 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,5,5,17,409,29455519])
    ⟨p2,p5,p5,p17,p409,p29455519,True.intro⟩ (by decide +kernel)

theorem p10240211180359 : Nat.Prime 10240211180359 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,37,59,3659,23741])
    ⟨p2,p3,p3,p3,p37,p59,p3659,p23741,True.intro⟩ (by decide +kernel)

theorem p10240211180377 : Nat.Prime 10240211180377 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3631,39169693])
    ⟨p2,p2,p2,p3,p3,p3631,p39169693,True.intro⟩ (by decide +kernel)

theorem p10240211180383 : Nat.Prime 10240211180383 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,29,41,151,500317])
    ⟨p2,p3,p19,p29,p41,p151,p500317,True.intro⟩ (by decide +kernel)

theorem p10240211180443 : Nat.Prime 10240211180443 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706701863407])
    ⟨p2,p3,p1706701863407,True.intro⟩ (by decide +kernel)

theorem p10240211180497 : Nat.Prime 10240211180497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,11,19,857,1191079])
    ⟨p2,p2,p2,p2,p3,p11,p19,p857,p1191079,True.intro⟩ (by decide +kernel)

theorem p10240211180729 : Nat.Prime 10240211180729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,37,70241,492523])
    ⟨p2,p2,p2,p37,p70241,p492523,True.intro⟩ (by decide +kernel)

theorem p10240211180747 : Nat.Prime 10240211180747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120105590373])
    ⟨p2,p5120105590373,True.intro⟩ (by decide +kernel)

theorem p10240211180959 : Nat.Prime 10240211180959 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,155154714863])
    ⟨p2,p3,p11,p155154714863,True.intro⟩ (by decide +kernel)

theorem p10240211181391 : Nat.Prime 10240211181391 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,83,577,7127443])
    ⟨p2,p3,p5,p83,p577,p7127443,True.intro⟩ (by decide +kernel)

theorem p10240211181467 : Nat.Prime 10240211181467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,107,137,1657,30113])
    ⟨p2,p7,p107,p137,p1657,p30113,True.intro⟩ (by decide +kernel)

theorem p10240211181491 : Nat.Prime 10240211181491 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024021118149])
    ⟨p2,p5,p1024021118149,True.intro⟩ (by decide +kernel)

theorem p10240211181527 : Nat.Prime 10240211181527 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,43,119072223041])
    ⟨p2,p43,p119072223041,True.intro⟩ (by decide +kernel)

theorem p10240211181953 : Nat.Prime 10240211181953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,199,402018341])
    ⟨p2,p2,p2,p2,p2,p2,p2,p199,p402018341,True.intro⟩ (by decide +kernel)

theorem p10240211182231 : Nat.Prime 10240211182231 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,73,271,283,20323])
    ⟨p2,p3,p3,p5,p73,p271,p283,p20323,True.intro⟩ (by decide +kernel)

theorem p10240211182603 : Nat.Prime 10240211182603 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706701863767])
    ⟨p2,p3,p1706701863767,True.intro⟩ (by decide +kernel)

theorem p10240211182939 : Nat.Prime 10240211182939 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,31,3547,1411049])
    ⟨p2,p3,p11,p31,p3547,p1411049,True.intro⟩ (by decide +kernel)

theorem p10240211183003 : Nat.Prime 10240211183003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,23,89,147133699])
    ⟨p2,p17,p23,p89,p147133699,True.intro⟩ (by decide +kernel)

theorem p10240211183107 : Nat.Prime 10240211183107 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,73,359,1123,57991])
    ⟨p2,p3,p73,p359,p1123,p57991,True.intro⟩ (by decide +kernel)

theorem p10240211183357 : Nat.Prime 10240211183357 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,2,7,11,103,322790669])
    ⟨p2,p2,p7,p11,p103,p322790669,True.intro⟩ (by decide +kernel)

theorem p10240211183381 : Nat.Prime 10240211183381 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,513829,996461])
    ⟨p2,p2,p5,p513829,p996461,True.intro⟩ (by decide +kernel)

theorem p10240211183399 : Nat.Prime 10240211183399 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,7,29,73,1427,34589])
    ⟨p2,p7,p7,p29,p73,p1427,p34589,True.intro⟩ (by decide +kernel)

theorem p10240211183933 : Nat.Prime 10240211183933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,137,18686516759])
    ⟨p2,p2,p137,p18686516759,True.intro⟩ (by decide +kernel)

theorem p10240211184187 : Nat.Prime 10240211184187 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,457,659,709,7993])
    ⟨p2,p3,p457,p659,p709,p7993,True.intro⟩ (by decide +kernel)

theorem p10240211184341 : Nat.Prime 10240211184341 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,53,71,139,199,4919])
    ⟨p2,p2,p5,p53,p71,p139,p199,p4919,True.intro⟩ (by decide +kernel)

theorem p10240211184389 : Nat.Prime 10240211184389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560052796097])
    ⟨p2,p2,p2560052796097,True.intro⟩ (by decide +kernel)

theorem p10240211184473 : Nat.Prime 10240211184473 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,60899,21018841])
    ⟨p2,p2,p2,p60899,p21018841,True.intro⟩ (by decide +kernel)

theorem p10240211185103 : Nat.Prime 10240211185103 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,26821,190899131])
    ⟨p2,p26821,p190899131,True.intro⟩ (by decide +kernel)

theorem p10240211185961 : Nat.Prime 10240211185961 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,7,17,107,2689,7477])
    ⟨p2,p2,p2,p5,p7,p17,p107,p2689,p7477,True.intro⟩ (by decide +kernel)

theorem p10240211186339 : Nat.Prime 10240211186339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,7,3023,34565647])
    ⟨p2,p7,p7,p3023,p34565647,True.intro⟩ (by decide +kernel)

theorem p10240211186341 : Nat.Prime 10240211186341 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,3,5,170670186439])
    ⟨p2,p2,p3,p5,p170670186439,True.intro⟩ (by decide +kernel)

theorem p10240211186347 : Nat.Prime 10240211186347 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706701864391])
    ⟨p2,p3,p1706701864391,True.intro⟩ (by decide +kernel)

theorem p10240211186449 : Nat.Prime 10240211186449 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,3,173,3083,399989])
    ⟨p2,p2,p2,p2,p3,p173,p3083,p399989,True.intro⟩ (by decide +kernel)

theorem p10240211186459 : Nat.Prime 10240211186459 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,465464144839])
    ⟨p2,p11,p465464144839,True.intro⟩ (by decide +kernel)

theorem p10240211186467 : Nat.Prime 10240211186467 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,479,3563051909])
    ⟨p2,p3,p479,p3563051909,True.intro⟩ (by decide +kernel)

theorem p10240211186483 : Nat.Prime 10240211186483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,269,19033849789])
    ⟨p2,p269,p19033849789,True.intro⟩ (by decide +kernel)

theorem p10240211186593 : Nat.Prime 10240211186593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,227,469906901])
    ⟨p2,p2,p2,p2,p2,p3,p227,p469906901,True.intro⟩ (by decide +kernel)

theorem p10240211187067 : Nat.Prime 10240211187067 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7937,30718729])
    ⟨p2,p3,p7,p7937,p30718729,True.intro⟩ (by decide +kernel)

theorem p10240211187161 : Nat.Prime 10240211187161 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,577,1871,237137])
    ⟨p2,p2,p2,p5,p577,p1871,p237137,True.intro⟩ (by decide +kernel)

theorem p10240211187179 : Nat.Prime 10240211187179 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,62467,11709281])
    ⟨p2,p7,p62467,p11709281,True.intro⟩ (by decide +kernel)

theorem p10240211187389 : Nat.Prime 10240211187389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,17,37,44725673])
    ⟨p2,p2,p7,p13,p17,p37,p44725673,True.intro⟩ (by decide +kernel)

theorem p10240211187551 : Nat.Prime 10240211187551 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,5,61,131,607,42223])
    ⟨p2,p5,p5,p61,p131,p607,p42223,True.intro⟩ (by decide +kernel)

theorem p10240211188043 : Nat.Prime 10240211188043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,137,569,5971087])
    ⟨p2,p11,p137,p569,p5971087,True.intro⟩ (by decide +kernel)

theorem p10240211188261 : Nat.Prime 10240211188261 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,3,5,1117,2137,23833])
    ⟨p2,p2,p3,p3,p5,p1117,p2137,p23833,True.intro⟩ (by decide +kernel)

theorem p10240211188303 : Nat.Prime 10240211188303 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,756607,2255731])
    ⟨p2,p3,p756607,p2255731,True.intro⟩ (by decide +kernel)

theorem p10240211188871 : Nat.Prime 10240211188871 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,5,13,173,455322863])
    ⟨p2,p5,p13,p173,p455322863,True.intro⟩ (by decide +kernel)

theorem p10240211189821 : Nat.Prime 10240211189821 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,31,5505489887])
    ⟨p2,p2,p3,p5,p31,p5505489887,True.intro⟩ (by decide +kernel)

theorem p10240211190203 : Nat.Prime 10240211190203 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,2609,14699,19073])
    ⟨p2,p7,p2609,p14699,p19073,True.intro⟩ (by decide +kernel)

theorem p10240211190589 : Nat.Prime 10240211190589 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,71,12019027219])
    ⟨p2,p2,p3,p71,p12019027219,True.intro⟩ (by decide +kernel)

theorem p10240211190611 : Nat.Prime 10240211190611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,101,113,257,349121])
    ⟨p2,p5,p101,p113,p257,p349121,True.intro⟩ (by decide +kernel)

theorem p10240211191109 : Nat.Prime 10240211191109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,277231,9234367])
    ⟨p2,p2,p277231,p9234367,True.intro⟩ (by decide +kernel)

theorem p10240211191237 : Nat.Prime 10240211191237 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,13,23,37,77135581])
    ⟨p2,p2,p3,p13,p23,p37,p77135581,True.intro⟩ (by decide +kernel)

theorem p10240211191253 : Nat.Prime 10240211191253 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,365721828259])
    ⟨p2,p2,p7,p365721828259,True.intro⟩ (by decide +kernel)

theorem p10240211191337 : Nat.Prime 10240211191337 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,7,53,492886561])
    ⟨p2,p2,p2,p7,p7,p53,p492886561,True.intro⟩ (by decide +kernel)

theorem p10240211191387 : Nat.Prime 10240211191387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,13879,11179099])
    ⟨p2,p3,p11,p13879,p11179099,True.intro⟩ (by decide +kernel)

theorem p10240211191471 : Nat.Prime 10240211191471 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,13,13,2019765521])
    ⟨p2,p3,p5,p13,p13,p2019765521,True.intro⟩ (by decide +kernel)

theorem p10240211191669 : Nat.Prime 10240211191669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,19,19,193,1549,7907])
    ⟨p2,p2,p3,p19,p19,p193,p1549,p7907,True.intro⟩ (by decide +kernel)

theorem p10240211192033 : Nat.Prime 10240211192033 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320006599751])
    ⟨p2,p2,p2,p2,p2,p320006599751,True.intro⟩ (by decide +kernel)

theorem p10240211192117 : Nat.Prime 10240211192117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,22259,115012031])
    ⟨p2,p2,p22259,p115012031,True.intro⟩ (by decide +kernel)

theorem p10240211192623 : Nat.Prime 10240211192623 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,10369,164596573])
    ⟨p2,p3,p10369,p164596573,True.intro⟩ (by decide +kernel)

theorem p10240211192677 : Nat.Prime 10240211192677 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,173,229,21540019])
    ⟨p2,p2,p3,p173,p229,p21540019,True.intro⟩ (by decide +kernel)

theorem p10240211192719 : Nat.Prime 10240211192719 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,71,587,3150053])
    ⟨p2,p3,p13,p71,p587,p3150053,True.intro⟩ (by decide +kernel)

theorem p10240211192803 : Nat.Prime 10240211192803 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706701865467])
    ⟨p2,p3,p1706701865467,True.intro⟩ (by decide +kernel)

theorem p10240211192999 : Nat.Prime 10240211192999 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,17,19,15851720113])
    ⟨p2,p17,p19,p15851720113,True.intro⟩ (by decide +kernel)

theorem p10240211193089 : Nat.Prime 10240211193089 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,181,191,1157063])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p181,p191,p1157063,True.intro⟩ (by decide +kernel)

theorem p10240211193109 : Nat.Prime 10240211193109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,3121,21032483])
    ⟨p2,p2,p3,p13,p3121,p21032483,True.intro⟩ (by decide +kernel)

theorem p10240211193143 : Nat.Prime 10240211193143 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,29,25222195057])
    ⟨p2,p7,p29,p25222195057,True.intro⟩ (by decide +kernel)

theorem p10240211193193 : Nat.Prime 10240211193193 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,142225155461])
    ⟨p2,p2,p2,p3,p3,p142225155461,True.intro⟩ (by decide +kernel)

theorem p10240211193257 : Nat.Prime 10240211193257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,41,2838196007])
    ⟨p2,p2,p2,p11,p41,p2838196007,True.intro⟩ (by decide +kernel)

theorem p10240211193319 : Nat.Prime 10240211193319 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,3,3,947,200246611])
    ⟨p2,p3,p3,p3,p947,p200246611,True.intro⟩ (by decide +kernel)

theorem p10240211193349 : Nat.Prime 10240211193349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,1831,466057309])
    ⟨p2,p2,p3,p1831,p466057309,True.intro⟩ (by decide +kernel)

theorem p10240211193371 : Nat.Prime 10240211193371 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,1024021119337])
    ⟨p2,p5,p1024021119337,True.intro⟩ (by decide +kernel)

theorem p10240211193533 : Nat.Prime 10240211193533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,99793,25653631])
    ⟨p2,p2,p99793,p25653631,True.intro⟩ (by decide +kernel)

theorem p10240211193713 : Nat.Prime 10240211193713 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,17,71,530251201])
    ⟨p2,p2,p2,p2,p17,p71,p530251201,True.intro⟩ (by decide +kernel)

theorem p10240211193769 : Nat.Prime 10240211193769 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,15541,9151609])
    ⟨p2,p2,p2,p3,p3,p15541,p9151609,True.intro⟩ (by decide +kernel)

theorem p10240211193913 : Nat.Prime 10240211193913 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,3,3,7,31,41,5328581])
    ⟨p2,p2,p2,p3,p3,p3,p7,p31,p41,p5328581,True.intro⟩ (by decide +kernel)

theorem p10240211194141 : Nat.Prime 10240211194141 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,331,515619899])
    ⟨p2,p2,p3,p5,p331,p515619899,True.intro⟩ (by decide +kernel)

theorem p10240211194183 : Nat.Prime 10240211194183 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,27211,2323001])
    ⟨p2,p3,p3,p3,p3,p27211,p2323001,True.intro⟩ (by decide +kernel)

theorem p10240211194219 : Nat.Prime 10240211194219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,108761,5230741])
    ⟨p2,p3,p3,p108761,p5230741,True.intro⟩ (by decide +kernel)

theorem p10240211194303 : Nat.Prime 10240211194303 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,29,167,5233,67343])
    ⟨p2,p3,p29,p167,p5233,p67343,True.intro⟩ (by decide +kernel)

theorem p10240211194337 : Nat.Prime 10240211194337 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,1123,284956901])
    ⟨p2,p2,p2,p2,p2,p1123,p284956901,True.intro⟩ (by decide +kernel)

theorem p10240211194361 : Nat.Prime 10240211194361 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,29,1261109753])
    ⟨p2,p2,p2,p5,p7,p29,p1261109753,True.intro⟩ (by decide +kernel)

theorem p10240211194429 : Nat.Prime 10240211194429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,47,109,166572503])
    ⟨p2,p2,p3,p47,p109,p166572503,True.intro⟩ (by decide +kernel)

theorem p10240211194547 : Nat.Prime 10240211194547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,349,14670789677])
    ⟨p2,p349,p14670789677,True.intro⟩ (by decide +kernel)

theorem p10240211194699 : Nat.Prime 10240211194699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,1783,56306353])
    ⟨p2,p3,p17,p1783,p56306353,True.intro⟩ (by decide +kernel)

theorem p10240211194771 : Nat.Prime 10240211194771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,43,487,16300099])
    ⟨p2,p3,p5,p43,p487,p16300099,True.intro⟩ (by decide +kernel)

theorem p10240211195117 : Nat.Prime 10240211195117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,2341,8467,18451])
    ⟨p2,p2,p7,p2341,p8467,p18451,True.intro⟩ (by decide +kernel)

theorem p10240211195219 : Nat.Prime 10240211195219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,227,22555531267])
    ⟨p2,p227,p22555531267,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
