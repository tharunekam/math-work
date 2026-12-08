import FourSetWitness
import FourProofP000
import FourProofP005
import FourProofP007
import FourProofP001
import FourProofP016
import FourProofP003
import FourProofP013
import FourProofP006
import FourProofP004
import FourProofP002
import FourProofP014
import FourProofP008
import FourProofP012
import FourProofP011
import FourProofP009
import FourProofP010
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p5898199 : Nat.Prime 5898199 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,101,9733])
    ⟨p2,p3,p101,p9733,True.intro⟩ (by decide +kernel)

theorem p5938913 : Nat.Prime 5938913 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,7,26513])
    ⟨p2,p2,p2,p2,p2,p7,p26513,True.intro⟩ (by decide +kernel)

theorem p5958473 : Nat.Prime 5958473 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,13,23,47,53])
    ⟨p2,p2,p2,p13,p23,p47,p53,True.intro⟩ (by decide +kernel)

theorem p5987803 : Nat.Prime 5987803 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,103,9689])
    ⟨p2,p3,p103,p9689,True.intro⟩ (by decide +kernel)

theorem p6046657 : Nat.Prime 6046657 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,2,2,2,2,2,3,7,11,409])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p11,p409,True.intro⟩ (by decide +kernel)

theorem p6086057 : Nat.Prime 6086057 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,29,37,709])
    ⟨p2,p2,p2,p29,p37,p709,True.intro⟩ (by decide +kernel)

theorem p6115667 : Nat.Prime 6115667 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3057833])
    ⟨p2,p3057833,True.intro⟩ (by decide +kernel)

theorem p6119959 : Nat.Prime 6119959 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,13,31,2531])
    ⟨p2,p3,p13,p31,p2531,True.intro⟩ (by decide +kernel)

theorem p6135523 : Nat.Prime 6135523 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,149,6863])
    ⟨p2,p3,p149,p6863,True.intro⟩ (by decide +kernel)

theorem p6265001 : Nat.Prime 6265001 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,5,5,5,5,7,179])
    ⟨p2,p2,p2,p5,p5,p5,p5,p7,p179,True.intro⟩ (by decide +kernel)

theorem p6355001 : Nat.Prime 6355001 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,5,5,5,5,31,41])
    ⟨p2,p2,p2,p5,p5,p5,p5,p31,p41,True.intro⟩ (by decide +kernel)

theorem p6405929 : Nat.Prime 6405929 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,800741])
    ⟨p2,p2,p2,p800741,True.intro⟩ (by decide +kernel)

theorem p6446513 : Nat.Prime 6446513 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,31,41,317])
    ⟨p2,p2,p2,p2,p31,p41,p317,True.intro⟩ (by decide +kernel)

theorem p6466847 : Nat.Prime 6466847 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,419,7717])
    ⟨p2,p419,p7717,True.intro⟩ (by decide +kernel)

theorem p6496379 : Nat.Prime 6496379 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,7,61,7607])
    ⟨p2,p7,p61,p7607,True.intro⟩ (by decide +kernel)

theorem p6497399 : Nat.Prime 6497399 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,3248699])
    ⟨p2,p3248699,True.intro⟩ (by decide +kernel)

theorem p6507587 : Nat.Prime 6507587 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,223,14591])
    ⟨p2,p223,p14591,True.intro⟩ (by decide +kernel)

theorem p6517519 : Nat.Prime 6517519 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,3,7,29,5351])
    ⟨p2,p3,p7,p29,p5351,True.intro⟩ (by decide +kernel)

theorem p6573661 : Nat.Prime 6573661 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,5,331,331])
    ⟨p2,p2,p3,p5,p331,p331,True.intro⟩ (by decide +kernel)

theorem p6640079 : Nat.Prime 6640079 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,1187,2797])
    ⟨p2,p1187,p2797,True.intro⟩ (by decide +kernel)

theorem p6651217 : Nat.Prime 6651217 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,2,3,3,11,13,17,19])
    ⟨p2,p2,p2,p2,p3,p3,p11,p13,p17,p19,True.intro⟩ (by decide +kernel)

theorem p6713279 : Nat.Prime 6713279 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,11,13,23473])
    ⟨p2,p11,p13,p23473,True.intro⟩ (by decide +kernel)

theorem p6723643 : Nat.Prime 6723643 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,1120607])
    ⟨p2,p3,p1120607,True.intro⟩ (by decide +kernel)

theorem p6781609 : Nat.Prime 6781609 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,2,3,3,131,719])
    ⟨p2,p2,p2,p3,p3,p131,p719,True.intro⟩ (by decide +kernel)

theorem p6805727 : Nat.Prime 6805727 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,67,50789])
    ⟨p2,p67,p50789,True.intro⟩ (by decide +kernel)

theorem p6848617 : Nat.Prime 6848617 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,461,619])
    ⟨p2,p2,p2,p3,p461,p619,True.intro⟩ (by decide +kernel)

theorem p6848657 : Nat.Prime 6848657 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,428041])
    ⟨p2,p2,p2,p2,p428041,True.intro⟩ (by decide +kernel)

theorem p6869633 : Nat.Prime 6869633 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,2,2,2,2,7,11,17,41])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p11,p17,p41,True.intro⟩ (by decide +kernel)

theorem p6932633 : Nat.Prime 6932633 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,7,43,2879])
    ⟨p2,p2,p2,p7,p43,p2879,True.intro⟩ (by decide +kernel)

theorem p7006607 : Nat.Prime 7006607 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3503303])
    ⟨p2,p3503303,True.intro⟩ (by decide +kernel)

theorem p7059617 : Nat.Prime 7059617 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,220613])
    ⟨p2,p2,p2,p2,p2,p220613,True.intro⟩ (by decide +kernel)

theorem p7070267 : Nat.Prime 7070267 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,17,61,487])
    ⟨p2,p7,p17,p61,p487,True.intro⟩ (by decide +kernel)

theorem p7091537 : Nat.Prime 7091537 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,443221])
    ⟨p2,p2,p2,p2,p443221,True.intro⟩ (by decide +kernel)

theorem p7134233 : Nat.Prime 7134233 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,7,23,29,191])
    ⟨p2,p2,p2,p7,p23,p29,p191,True.intro⟩ (by decide +kernel)

theorem p7166321 : Nat.Prime 7166321 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,5,7,67,191])
    ⟨p2,p2,p2,p2,p5,p7,p67,p191,True.intro⟩ (by decide +kernel)

theorem p7190957 : Nat.Prime 7190957 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,29,61991])
    ⟨p2,p2,p29,p61991,True.intro⟩ (by decide +kernel)

theorem p7198483 : Nat.Prime 7198483 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,809,1483])
    ⟨p2,p3,p809,p1483,True.intro⟩ (by decide +kernel)

theorem p7219963 : Nat.Prime 7219963 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,3,19,31,227])
    ⟨p2,p3,p3,p3,p19,p31,p227,True.intro⟩ (by decide +kernel)

theorem p7230647 : Nat.Prime 7230647 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,443,8161])
    ⟨p2,p443,p8161,True.intro⟩ (by decide +kernel)

theorem p7241183 : Nat.Prime 7241183 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,13,23,12109])
    ⟨p2,p13,p23,p12109,True.intro⟩ (by decide +kernel)

theorem p7252187 : Nat.Prime 7252187 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,19,139,1373])
    ⟨p2,p19,p139,p1373,True.intro⟩ (by decide +kernel)

theorem p7284569 : Nat.Prime 7284569 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,17,29,1847])
    ⟨p2,p2,p2,p17,p29,p1847,True.intro⟩ (by decide +kernel)

theorem p7327847 : Nat.Prime 7327847 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,23,241,661])
    ⟨p2,p23,p241,p661,True.intro⟩ (by decide +kernel)

theorem p7349513 : Nat.Prime 7349513 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,23,59,677])
    ⟨p2,p2,p2,p23,p59,p677,True.intro⟩ (by decide +kernel)

theorem p7360363 : Nat.Prime 7360363 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,3,136303])
    ⟨p2,p3,p3,p3,p136303,True.intro⟩ (by decide +kernel)

theorem p7392953 : Nat.Prime 7392953 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,7,97,1361])
    ⟨p2,p2,p2,p7,p97,p1361,True.intro⟩ (by decide +kernel)

theorem p7423961 : Nat.Prime 7423961 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,5,185599])
    ⟨p2,p2,p2,p5,p185599,True.intro⟩ (by decide +kernel)

theorem p7430107 : Nat.Prime 7430107 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,59,139,151])
    ⟨p2,p3,p59,p139,p151,True.intro⟩ (by decide +kernel)

theorem p7447439 : Nat.Prime 7447439 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,3723719])
    ⟨p2,p3723719,True.intro⟩ (by decide +kernel)

theorem p7458299 : Nat.Prime 7458299 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,19,196271])
    ⟨p2,p19,p196271,True.intro⟩ (by decide +kernel)

theorem p7513073 : Nat.Prime 7513073 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,7,7,7,37,37])
    ⟨p2,p2,p2,p2,p7,p7,p7,p37,p37,True.intro⟩ (by decide +kernel)

theorem p7556999 : Nat.Prime 7556999 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,3778499])
    ⟨p2,p3778499,True.intro⟩ (by decide +kernel)

theorem p7579003 : Nat.Prime 7579003 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,607,2081])
    ⟨p2,p3,p607,p2081,True.intro⟩ (by decide +kernel)

theorem p7656281 : Nat.Prime 7656281 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,5,277,691])
    ⟨p2,p2,p2,p5,p277,p691,True.intro⟩ (by decide +kernel)

theorem p7711723 : Nat.Prime 7711723 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,428429])
    ⟨p2,p3,p3,p428429,True.intro⟩ (by decide +kernel)

theorem p7778447 : Nat.Prime 7778447 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,13,299171])
    ⟨p2,p13,p299171,True.intro⟩ (by decide +kernel)

theorem p7789657 : Nat.Prime 7789657 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,2,3,7,199,233])
    ⟨p2,p2,p2,p3,p7,p199,p233,True.intro⟩ (by decide +kernel)

theorem p7823203 : Nat.Prime 7823203 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,1303867])
    ⟨p2,p3,p1303867,True.intro⟩ (by decide +kernel)

theorem p7826099 : Nat.Prime 7826099 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,431,1297])
    ⟨p2,p7,p431,p1297,True.intro⟩ (by decide +kernel)

theorem p7845587 : Nat.Prime 7845587 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,7,223,359])
    ⟨p2,p7,p7,p223,p359,True.intro⟩ (by decide +kernel)

theorem p7856803 : Nat.Prime 7856803 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,37,47,251])
    ⟨p2,p3,p3,p37,p47,p251,True.intro⟩ (by decide +kernel)

theorem p7921057 : Nat.Prime 7921057 :=
  prime_packet (g:=15) (width:=24) (qs:=[2,2,2,2,2,3,11,13,577])
    ⟨p2,p2,p2,p2,p2,p3,p11,p13,p577,True.intro⟩ (by decide +kernel)

theorem p7946747 : Nat.Prime 7946747 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,71,191,293])
    ⟨p2,p71,p191,p293,True.intro⟩ (by decide +kernel)

theorem p8025883 : Nat.Prime 8025883 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,1337647])
    ⟨p2,p3,p1337647,True.intro⟩ (by decide +kernel)

theorem p8048567 : Nat.Prime 8048567 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,251,16033])
    ⟨p2,p251,p16033,True.intro⟩ (by decide +kernel)

theorem p8066561 : Nat.Prime 8066561 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,2,2,2,2,5,23,137])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p23,p137,True.intro⟩ (by decide +kernel)

theorem p8082211 : Nat.Prime 8082211 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,5,67,4021])
    ⟨p2,p3,p5,p67,p4021,True.intro⟩ (by decide +kernel)

theorem p8128187 : Nat.Prime 8128187 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,11,53,6971])
    ⟨p2,p11,p53,p6971,True.intro⟩ (by decide +kernel)

theorem p8162299 : Nat.Prime 8162299 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,3,3,453461])
    ⟨p2,p3,p3,p453461,True.intro⟩ (by decide +kernel)

theorem p8185259 : Nat.Prime 8185259 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,4092629])
    ⟨p2,p4092629,True.intro⟩ (by decide +kernel)

theorem p8288633 : Nat.Prime 8288633 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,11,131,719])
    ⟨p2,p2,p2,p11,p131,p719,True.intro⟩ (by decide +kernel)

theorem p8334713 : Nat.Prime 8334713 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,569,1831])
    ⟨p2,p2,p2,p569,p1831,True.intro⟩ (by decide +kernel)

theorem p8392607 : Nat.Prime 8392607 :=
  prime_packet (g:=5) (width:=25) (qs:=[2,4196303])
    ⟨p2,p4196303,True.intro⟩ (by decide +kernel)

theorem p8427403 : Nat.Prime 8427403 :=
  prime_packet (g:=2) (width:=25) (qs:=[2,3,3,3,3,52021])
    ⟨p2,p3,p3,p3,p3,p52021,True.intro⟩ (by decide +kernel)

theorem p8462249 : Nat.Prime 8462249 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,1057781])
    ⟨p2,p2,p2,p1057781,True.intro⟩ (by decide +kernel)

theorem p8508881 : Nat.Prime 8508881 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,2,5,31,47,73])
    ⟨p2,p2,p2,p2,p5,p31,p47,p73,True.intro⟩ (by decide +kernel)

theorem p8512129 : Nat.Prime 8512129 :=
  prime_packet (g:=11) (width:=25) (qs:=[2,2,2,2,2,2,2,3,3,3,3,821])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p821,True.intro⟩ (by decide +kernel)

theorem p8567297 : Nat.Prime 8567297 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,2,2,2,2,2,2,29,577])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p29,p577,True.intro⟩ (by decide +kernel)

theorem p8637697 : Nat.Prime 8637697 :=
  prime_packet (g:=7) (width:=25) (qs:=[2,2,2,2,2,2,2,2,3,3,23,163])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p23,p163,True.intro⟩ (by decide +kernel)

theorem p8720177 : Nat.Prime 8720177 :=
  prime_packet (g:=3) (width:=25) (qs:=[2,2,2,2,31,17581])
    ⟨p2,p2,p2,p2,p31,p17581,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
