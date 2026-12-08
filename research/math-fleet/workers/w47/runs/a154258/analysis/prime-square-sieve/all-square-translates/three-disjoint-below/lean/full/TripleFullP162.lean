import AllSquareTriples
import TripleFullP000
import TripleFullP047
import TripleFullP002
import TripleFullP107
import TripleFullP127
import TripleFullP009
import TripleFullP093
import TripleFullP001
import TripleFullP004
import TripleFullP054
import TripleFullP119
import TripleFullP071
import TripleFullP063
import TripleFullP066
import TripleFullP027
import TripleFullP086
import TripleFullP014
import TripleFullP082
import TripleFullP128
import TripleFullP099
import TripleFullP018
import TripleFullP035
import TripleFullP049
import TripleFullP115
import TripleFullP016
import TripleFullP081
import TripleFullP090
import TripleFullP111
import TripleFullP005
import TripleFullP025
import TripleFullP133
import TripleFullP058
import TripleFullP123
import TripleFullP137
import TripleFullP092
import TripleFullP102
import TripleFullP140
import TripleFullP094
import TripleFullP006
import TripleFullP041
import TripleFullP085
import TripleFullP118
import TripleFullP042
import TripleFullP116
import TripleFullP045
import TripleFullP019
import TripleFullP125
import TripleFullP007
import TripleFullP011
import TripleFullP096
import TripleFullP031
import TripleFullP130
import TripleFullP139
import TripleFullP117
import TripleFullP051
import TripleFullP132
import TripleFullP068
import TripleFullP078
import TripleFullP048
import TripleFullP076
import TripleFullP003
import TripleFullP065
import TripleFullP053
import TripleFullP105
import TripleFullP138
import TripleFullP141
import TripleFullP112
import TripleFullP020
import TripleFullP056
import TripleFullP032
import TripleFullP113
import TripleFullP097
import TripleFullP010
import TripleFullP131
import TripleFullP044
import TripleFullP083
import TripleFullP120
import TripleFullP036
import TripleFullP126
import TripleFullP087
import TripleFullP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240172767553 : Nat.Prime 10240172767553 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,2,7,13,31,349,162517])
    ⟨p2,p2,p2,p2,p2,p2,p7,p13,p31,p349,p162517,True.intro⟩ (by decide +kernel)

theorem p10240172768773 : Nat.Prime 10240172768773 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,1193,238431889])
    ⟨p2,p2,p3,p3,p1193,p238431889,True.intro⟩ (by decide +kernel)

theorem p10240172771357 : Nat.Prime 10240172771357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,11,21157381759])
    ⟨p2,p2,p11,p11,p21157381759,True.intro⟩ (by decide +kernel)

theorem p10240172772127 : Nat.Prime 10240172772127 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,7213,21510347])
    ⟨p2,p3,p11,p7213,p21510347,True.intro⟩ (by decide +kernel)

theorem p10240172772169 : Nat.Prime 10240172772169 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,599,2671,266683])
    ⟨p2,p2,p2,p3,p599,p2671,p266683,True.intro⟩ (by decide +kernel)

theorem p10240172772253 : Nat.Prime 10240172772253 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,307,2779634303])
    ⟨p2,p2,p3,p307,p2779634303,True.intro⟩ (by decide +kernel)

theorem p10240172772721 : Nat.Prime 10240172772721 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,5,11,3163,1226321])
    ⟨p2,p2,p2,p2,p3,p5,p11,p3163,p1226321,True.intro⟩ (by decide +kernel)

theorem p10240172773609 : Nat.Prime 10240172773609 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,2,2,3,574157,743131])
    ⟨p2,p2,p2,p3,p574157,p743131,True.intro⟩ (by decide +kernel)

theorem p10240172773813 : Nat.Prime 10240172773813 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,36677,7755521])
    ⟨p2,p2,p3,p3,p36677,p7755521,True.intro⟩ (by decide +kernel)

theorem p10240172774593 : Nat.Prime 10240172774593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,12401,4300801])
    ⟨p2,p2,p2,p2,p2,p2,p3,p12401,p4300801,True.intro⟩ (by decide +kernel)

theorem p10240172774659 : Nat.Prime 10240172774659 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,23,24734716847])
    ⟨p2,p3,p3,p23,p24734716847,True.intro⟩ (by decide +kernel)

theorem p10240172774677 : Nat.Prime 10240172774677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,13,467,46853771])
    ⟨p2,p2,p3,p3,p13,p467,p46853771,True.intro⟩ (by decide +kernel)

theorem p10240172774761 : Nat.Prime 10240172774761 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,5,71,18289,65717])
    ⟨p2,p2,p2,p3,p5,p71,p18289,p65717,True.intro⟩ (by decide +kernel)

theorem p10240172775097 : Nat.Prime 10240172775097 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,11,251,809,191021])
    ⟨p2,p2,p2,p3,p11,p251,p809,p191021,True.intro⟩ (by decide +kernel)

theorem p10240172775101 : Nat.Prime 10240172775101 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,107,957025493])
    ⟨p2,p2,p5,p5,p107,p957025493,True.intro⟩ (by decide +kernel)

theorem p10240172775103 : Nat.Prime 10240172775103 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,29,14731,3995083])
    ⟨p2,p3,p29,p14731,p3995083,True.intro⟩ (by decide +kernel)

theorem p10240172775109 : Nat.Prime 10240172775109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,41,547,12683339])
    ⟨p2,p2,p3,p3,p41,p547,p12683339,True.intro⟩ (by decide +kernel)

theorem p10240172776219 : Nat.Prime 10240172776219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,7,11,452344411])
    ⟨p2,p3,p7,p7,p7,p11,p452344411,True.intro⟩ (by decide +kernel)

theorem p10240172776237 : Nat.Prime 10240172776237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,563,3779,30853])
    ⟨p2,p2,p3,p13,p563,p3779,p30853,True.intro⟩ (by decide +kernel)

theorem p10240172778677 : Nat.Prime 10240172778677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,150590776157])
    ⟨p2,p2,p17,p150590776157,True.intro⟩ (by decide +kernel)

theorem p10240172778853 : Nat.Prime 10240172778853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,373,673,377711])
    ⟨p2,p2,p3,p3,p3,p373,p673,p377711,True.intro⟩ (by decide +kernel)

theorem p10240172779009 : Nat.Prime 10240172779009 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,3,6666779153])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p6666779153,True.intro⟩ (by decide +kernel)

theorem p10240172779303 : Nat.Prime 10240172779303 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568898487739])
    ⟨p2,p3,p3,p568898487739,True.intro⟩ (by decide +kernel)

theorem p10240172779607 : Nat.Prime 10240172779607 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,3539,18789101])
    ⟨p2,p7,p11,p3539,p18789101,True.intro⟩ (by decide +kernel)

theorem p10240172779621 : Nat.Prime 10240172779621 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,5,7,307,79418123])
    ⟨p2,p2,p3,p5,p7,p307,p79418123,True.intro⟩ (by decide +kernel)

theorem p10240172779853 : Nat.Prime 10240172779853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560043194963])
    ⟨p2,p2,p2560043194963,True.intro⟩ (by decide +kernel)

theorem p10240172779999 : Nat.Prime 10240172779999 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,61,179,22329301])
    ⟨p2,p3,p7,p61,p179,p22329301,True.intro⟩ (by decide +kernel)

theorem p10240172780021 : Nat.Prime 10240172780021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,1181,4363,99367])
    ⟨p2,p2,p5,p1181,p4363,p99367,True.intro⟩ (by decide +kernel)

theorem p10240172780077 : Nat.Prime 10240172780077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,31,1439,6376499])
    ⟨p2,p2,p3,p3,p31,p1439,p6376499,True.intro⟩ (by decide +kernel)

theorem p10240172780251 : Nat.Prime 10240172780251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,5,7,1950509101])
    ⟨p2,p3,p5,p5,p5,p7,p1950509101,True.intro⟩ (by decide +kernel)

theorem p10240172780429 : Nat.Prime 10240172780429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,104761,24436987])
    ⟨p2,p2,p104761,p24436987,True.intro⟩ (by decide +kernel)

theorem p10240172781023 : Nat.Prime 10240172781023 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,223,1350589921])
    ⟨p2,p17,p223,p1350589921,True.intro⟩ (by decide +kernel)

theorem p10240172781061 : Nat.Prime 10240172781061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,337,3613,140171])
    ⟨p2,p2,p3,p5,p337,p3613,p140171,True.intro⟩ (by decide +kernel)

theorem p10240172781133 : Nat.Prime 10240172781133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,229,233,1237,1847])
    ⟨p2,p2,p3,p7,p229,p233,p1237,p1847,True.intro⟩ (by decide +kernel)

theorem p10240172781589 : Nat.Prime 10240172781589 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,887,17207,18637])
    ⟨p2,p2,p3,p3,p887,p17207,p18637,True.intro⟩ (by decide +kernel)

theorem p10240172781649 : Nat.Prime 10240172781649 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,19,11228259629])
    ⟨p2,p2,p2,p2,p3,p19,p11228259629,True.intro⟩ (by decide +kernel)

theorem p10240172782031 : Nat.Prime 10240172782031 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,5051,202735553])
    ⟨p2,p5,p5051,p202735553,True.intro⟩ (by decide +kernel)

theorem p10240172782523 : Nat.Prime 10240172782523 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,9091,29642309])
    ⟨p2,p19,p9091,p29642309,True.intro⟩ (by decide +kernel)

theorem p10240172782531 : Nat.Prime 10240172782531 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,233,30577,47911])
    ⟨p2,p3,p5,p233,p30577,p47911,True.intro⟩ (by decide +kernel)

theorem p10240172782601 : Nat.Prime 10240172782601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,51200863913])
    ⟨p2,p2,p2,p5,p5,p51200863913,True.intro⟩ (by decide +kernel)

theorem p10240172782657 : Nat.Prime 10240172782657 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,53334233243])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53334233243,True.intro⟩ (by decide +kernel)

theorem p10240172782963 : Nat.Prime 10240172782963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706695463827])
    ⟨p2,p3,p1706695463827,True.intro⟩ (by decide +kernel)

theorem p10240172783089 : Nat.Prime 10240172783089 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,139,1193,1286503])
    ⟨p2,p2,p2,p2,p3,p139,p1193,p1286503,True.intro⟩ (by decide +kernel)

theorem p10240172783131 : Nat.Prime 10240172783131 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,5,17,19,1056777377])
    ⟨p2,p3,p5,p17,p19,p1056777377,True.intro⟩ (by decide +kernel)

theorem p10240172783311 : Nat.Prime 10240172783311 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,199,1715271823])
    ⟨p2,p3,p5,p199,p1715271823,True.intro⟩ (by decide +kernel)

theorem p10240172783371 : Nat.Prime 10240172783371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,191,2729,218287])
    ⟨p2,p3,p3,p5,p191,p2729,p218287,True.intro⟩ (by decide +kernel)

theorem p10240172783539 : Nat.Prime 10240172783539 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,100393850819])
    ⟨p2,p3,p17,p100393850819,True.intro⟩ (by decide +kernel)

theorem p10240172783837 : Nat.Prime 10240172783837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,950723,2692733])
    ⟨p2,p2,p950723,p2692733,True.intro⟩ (by decide +kernel)

theorem p10240172784437 : Nat.Prime 10240172784437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,177113,2064899])
    ⟨p2,p2,p7,p177113,p2064899,True.intro⟩ (by decide +kernel)

theorem p10240172785309 : Nat.Prime 10240172785309 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,587,2029,716483])
    ⟨p2,p2,p3,p587,p2029,p716483,True.intro⟩ (by decide +kernel)

theorem p10240172785597 : Nat.Prime 10240172785597 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,13,79,911,912089])
    ⟨p2,p2,p3,p13,p79,p911,p912089,True.intro⟩ (by decide +kernel)

theorem p10240172785603 : Nat.Prime 10240172785603 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,248179,254699])
    ⟨p2,p3,p3,p3,p3,p248179,p254699,True.intro⟩ (by decide +kernel)

theorem p10240172785963 : Nat.Prime 10240172785963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,1543,52670909])
    ⟨p2,p3,p3,p7,p1543,p52670909,True.intro⟩ (by decide +kernel)

theorem p10240172785979 : Nat.Prime 10240172785979 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,71,113,311,541,3793])
    ⟨p2,p71,p113,p311,p541,p3793,True.intro⟩ (by decide +kernel)

theorem p10240172786021 : Nat.Prime 10240172786021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,17,23,1309485011])
    ⟨p2,p2,p5,p17,p23,p1309485011,True.intro⟩ (by decide +kernel)

theorem p10240172786419 : Nat.Prime 10240172786419 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706695464403])
    ⟨p2,p3,p1706695464403,True.intro⟩ (by decide +kernel)

theorem p10240172786539 : Nat.Prime 10240172786539 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,4217,134905973])
    ⟨p2,p3,p3,p4217,p134905973,True.intro⟩ (by decide +kernel)

theorem p10240172787071 : Nat.Prime 10240172787071 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,1024017278707])
    ⟨p2,p5,p1024017278707,True.intro⟩ (by decide +kernel)

theorem p10240172787359 : Nat.Prime 10240172787359 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5120086393679])
    ⟨p2,p5120086393679,True.intro⟩ (by decide +kernel)

theorem p10240172787749 : Nat.Prime 10240172787749 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,53,83,581960263])
    ⟨p2,p2,p53,p83,p581960263,True.intro⟩ (by decide +kernel)

theorem p10240172787893 : Nat.Prime 10240172787893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1213,20129,104849])
    ⟨p2,p2,p1213,p20129,p104849,True.intro⟩ (by decide +kernel)

theorem p10240172787947 : Nat.Prime 10240172787947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3461,1479366193])
    ⟨p2,p3461,p1479366193,True.intro⟩ (by decide +kernel)

theorem p10240172788003 : Nat.Prime 10240172788003 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,47,229,487,325607])
    ⟨p2,p3,p47,p229,p487,p325607,True.intro⟩ (by decide +kernel)

theorem p10240172788633 : Nat.Prime 10240172788633 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,31,43,43,151,49297])
    ⟨p2,p2,p2,p3,p31,p43,p43,p151,p49297,True.intro⟩ (by decide +kernel)

theorem p10240172788639 : Nat.Prime 10240172788639 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,17,41,3719,50647])
    ⟨p2,p3,p13,p17,p41,p3719,p50647,True.intro⟩ (by decide +kernel)

theorem p10240172788691 : Nat.Prime 10240172788691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,113,697084601])
    ⟨p2,p5,p13,p113,p697084601,True.intro⟩ (by decide +kernel)

theorem p10240172789849 : Nat.Prime 10240172789849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,8963,142811737])
    ⟨p2,p2,p2,p8963,p142811737,True.intro⟩ (by decide +kernel)

theorem p10240172789867 : Nat.Prime 10240172789867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,107,47851274719])
    ⟨p2,p107,p47851274719,True.intro⟩ (by decide +kernel)

theorem p10240172790139 : Nat.Prime 10240172790139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,3,599,35175817])
    ⟨p2,p3,p3,p3,p3,p3,p599,p35175817,True.intro⟩ (by decide +kernel)

theorem p10240172790233 : Nat.Prime 10240172790233 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,7,7,11,11,215891651])
    ⟨p2,p2,p2,p7,p7,p11,p11,p215891651,True.intro⟩ (by decide +kernel)

theorem p10240172790563 : Nat.Prime 10240172790563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,13,8599,4163833])
    ⟨p2,p11,p13,p8599,p4163833,True.intro⟩ (by decide +kernel)

theorem p10240172790931 : Nat.Prime 10240172790931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,103,1104657259])
    ⟨p2,p3,p3,p5,p103,p1104657259,True.intro⟩ (by decide +kernel)

theorem p10240172790941 : Nat.Prime 10240172790941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,2609,196247083])
    ⟨p2,p2,p5,p2609,p196247083,True.intro⟩ (by decide +kernel)

theorem p10240172790943 : Nat.Prime 10240172790943 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,23,74204150659])
    ⟨p2,p3,p23,p74204150659,True.intro⟩ (by decide +kernel)

theorem p10240172791213 : Nat.Prime 10240172791213 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,7,7,13,43,241,257,503])
    ⟨p2,p2,p3,p7,p7,p13,p43,p241,p257,p503,True.intro⟩ (by decide +kernel)

theorem p10240172791367 : Nat.Prime 10240172791367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,727,1006108547])
    ⟨p2,p7,p727,p1006108547,True.intro⟩ (by decide +kernel)

theorem p10240172791393 : Nat.Prime 10240172791393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,17,191,32851391])
    ⟨p2,p2,p2,p2,p2,p3,p17,p191,p32851391,True.intro⟩ (by decide +kernel)

theorem p10240172791993 : Nat.Prime 10240172791993 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,11,13,994577777])
    ⟨p2,p2,p2,p3,p3,p11,p13,p994577777,True.intro⟩ (by decide +kernel)

theorem p10240172792233 : Nat.Prime 10240172792233 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,47,79,887,129553])
    ⟨p2,p2,p2,p3,p47,p79,p887,p129553,True.intro⟩ (by decide +kernel)

theorem p10240172792257 : Nat.Prime 10240172792257 :=
  prime_packet (g:=31) (width:=45) (qs:=[2,2,2,2,2,2,3,11,151,32109713])
    ⟨p2,p2,p2,p2,p2,p2,p3,p11,p151,p32109713,True.intro⟩ (by decide +kernel)

theorem p10240172792461 : Nat.Prime 10240172792461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,13,23,1231,51521])
    ⟨p2,p2,p3,p3,p3,p5,p13,p23,p1231,p51521,True.intro⟩ (by decide +kernel)

theorem p10240172792741 : Nat.Prime 10240172792741 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,46546239967])
    ⟨p2,p2,p5,p11,p46546239967,True.intro⟩ (by decide +kernel)

theorem p10240172792873 : Nat.Prime 10240172792873 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,487,238943737])
    ⟨p2,p2,p2,p11,p487,p238943737,True.intro⟩ (by decide +kernel)

theorem p10240172792903 : Nat.Prime 10240172792903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,41,1913,5021519])
    ⟨p2,p13,p41,p1913,p5021519,True.intro⟩ (by decide +kernel)

theorem p10240172792981 : Nat.Prime 10240172792981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,13,3029636921])
    ⟨p2,p2,p5,p13,p13,p3029636921,True.intro⟩ (by decide +kernel)

theorem p10240172793047 : Nat.Prime 10240172793047 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,7,347,2107898887])
    ⟨p2,p7,p347,p2107898887,True.intro⟩ (by decide +kernel)

theorem p10240172793197 : Nat.Prime 10240172793197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,23,23,103,677,69401])
    ⟨p2,p2,p23,p23,p103,p677,p69401,True.intro⟩ (by decide +kernel)

theorem p10240172793241 : Nat.Prime 10240172793241 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,13,6564213329])
    ⟨p2,p2,p2,p3,p5,p13,p6564213329,True.intro⟩ (by decide +kernel)

theorem p10240172793317 : Nat.Prime 10240172793317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560043198329])
    ⟨p2,p2,p2560043198329,True.intro⟩ (by decide +kernel)

theorem p10240172793443 : Nat.Prime 10240172793443 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,311,16463300311])
    ⟨p2,p311,p16463300311,True.intro⟩ (by decide +kernel)

theorem p10240172793841 : Nat.Prime 10240172793841 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,2,3,5,11,17,23,31,320011])
    ⟨p2,p2,p2,p2,p3,p5,p11,p17,p23,p31,p320011,True.intro⟩ (by decide +kernel)

theorem p10240172793943 : Nat.Prime 10240172793943 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,7,13,17,173,6377047])
    ⟨p2,p3,p7,p13,p17,p173,p6377047,True.intro⟩ (by decide +kernel)

theorem p10240172794003 : Nat.Prime 10240172794003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,53,3911,8233649])
    ⟨p2,p3,p53,p3911,p8233649,True.intro⟩ (by decide +kernel)

theorem p10240172794127 : Nat.Prime 10240172794127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,29,16050427577])
    ⟨p2,p11,p29,p16050427577,True.intro⟩ (by decide +kernel)

theorem p10240172794223 : Nat.Prime 10240172794223 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,43,83,9157,22381])
    ⟨p2,p7,p43,p83,p9157,p22381,True.intro⟩ (by decide +kernel)

theorem p10240172794237 : Nat.Prime 10240172794237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,11,11082438089])
    ⟨p2,p2,p3,p7,p11,p11082438089,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
