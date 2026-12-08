import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP124
import TripleFullP104
import TripleFullP081
import TripleFullP129
import TripleFullP125
import TripleFullP005
import TripleFullP010
import TripleFullP039
import TripleFullP015
import TripleFullP068
import TripleFullP004
import TripleFullP008
import TripleFullP009
import TripleFullP126
import TripleFullP127
import TripleFullP031
import TripleFullP079
import TripleFullP141
import TripleFullP132
import TripleFullP139
import TripleFullP007
import TripleFullP075
import TripleFullP089
import TripleFullP113
import TripleFullP049
import TripleFullP077
import TripleFullP131
import TripleFullP116
import TripleFullP011
import TripleFullP041
import TripleFullP082
import TripleFullP042
import TripleFullP088
import TripleFullP120
import TripleFullP102
import TripleFullP002
import TripleFullP086
import TripleFullP135
import TripleFullP112
import TripleFullP118
import TripleFullP134
import TripleFullP107
import TripleFullP136
import TripleFullP062
import TripleFullP045
import TripleFullP071
import TripleFullP096
import TripleFullP087
import TripleFullP101
import TripleFullP128
import TripleFullP057
import TripleFullP061
import TripleFullP138
import TripleFullP098
import TripleFullP022
import TripleFullP123
import TripleFullP105
import TripleFullP027
import TripleFullP103
import TripleFullP003
import TripleFullP056
import TripleFullP067
import TripleFullP142
import TripleFullP028
import TripleFullP060
import TripleFullP133
import TripleFullP037
import TripleFullP097
import TripleFullP064
import TripleFullP099
import TripleFullP013
import TripleFullP085
import TripleFullP016
import TripleFullP122

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240326401887 : Nat.Prime 10240326401887 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,7,79,373,829,1109])
    ⟨p2,p3,p3,p3,p7,p79,p373,p829,p1109,True.intro⟩ (by decide +kernel)

theorem p10240326401923 : Nat.Prime 10240326401923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,67,8491149587])
    ⟨p2,p3,p3,p67,p8491149587,True.intro⟩ (by decide +kernel)

theorem p10240326402029 : Nat.Prime 10240326402029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,137,163,114642497])
    ⟨p2,p2,p137,p163,p114642497,True.intro⟩ (by decide +kernel)

theorem p10240326402197 : Nat.Prime 10240326402197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,19,29,109,3875101])
    ⟨p2,p2,p11,p19,p29,p109,p3875101,True.intro⟩ (by decide +kernel)

theorem p10240326402209 : Nat.Prime 10240326402209 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,45715742867])
    ⟨p2,p2,p2,p2,p2,p7,p45715742867,True.intro⟩ (by decide +kernel)

theorem p10240326402247 : Nat.Prime 10240326402247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,103,113,193,463,547])
    ⟨p2,p3,p3,p103,p113,p193,p463,p547,True.intro⟩ (by decide +kernel)

theorem p10240326402263 : Nat.Prime 10240326402263 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,43,10824869347])
    ⟨p2,p11,p43,p10824869347,True.intro⟩ (by decide +kernel)

theorem p10240326402269 : Nat.Prime 10240326402269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3659,8161,85733])
    ⟨p2,p2,p3659,p8161,p85733,True.intro⟩ (by decide +kernel)

theorem p10240326402311 : Nat.Prime 10240326402311 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,19,431,125049779])
    ⟨p2,p5,p19,p431,p125049779,True.intro⟩ (by decide +kernel)

theorem p10240326402401 : Nat.Prime 10240326402401 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,5,13859,923617])
    ⟨p2,p2,p2,p2,p2,p5,p5,p13859,p923617,True.intro⟩ (by decide +kernel)

theorem p10240326402409 : Nat.Prime 10240326402409 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,2927,6761,7187])
    ⟨p2,p2,p2,p3,p3,p2927,p6761,p7187,True.intro⟩ (by decide +kernel)

theorem p10240326402431 : Nat.Prime 10240326402431 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,71,14422994933])
    ⟨p2,p5,p71,p14422994933,True.intro⟩ (by decide +kernel)

theorem p10240326402499 : Nat.Prime 10240326402499 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,31,18351839431])
    ⟨p2,p3,p3,p31,p18351839431,True.intro⟩ (by decide +kernel)

theorem p10240326402599 : Nat.Prime 10240326402599 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,277,18484343687])
    ⟨p2,p277,p18484343687,True.intro⟩ (by decide +kernel)

theorem p10240340244829 : Nat.Prime 10240340244829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,103,8285064923])
    ⟨p2,p2,p3,p103,p8285064923,True.intro⟩ (by decide +kernel)

theorem p10240341448891 : Nat.Prime 10240341448891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,157,6659,46643])
    ⟨p2,p3,p5,p7,p157,p6659,p46643,True.intro⟩ (by decide +kernel)

theorem p10240341820991 : Nat.Prime 10240341820991 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,59,6079,2855159])
    ⟨p2,p5,p59,p6079,p2855159,True.intro⟩ (by decide +kernel)

theorem p10240342423253 : Nat.Prime 10240342423253 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560085605813])
    ⟨p2,p2,p2560085605813,True.intro⟩ (by decide +kernel)

theorem p10240342795129 : Nat.Prime 10240342795129 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,131,857,3800591])
    ⟨p2,p2,p2,p3,p131,p857,p3800591,True.intro⟩ (by decide +kernel)

theorem p10240355322541 : Nat.Prime 10240355322541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,7,8127266129])
    ⟨p2,p2,p3,p3,p5,p7,p8127266129,True.intro⟩ (by decide +kernel)

theorem p10240357558163 : Nat.Prime 10240357558163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,47,108939974023])
    ⟨p2,p47,p108939974023,True.intro⟩ (by decide +kernel)

theorem p10240358537203 : Nat.Prime 10240358537203 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706726422867])
    ⟨p2,p3,p1706726422867,True.intro⟩ (by decide +kernel)

theorem p10240359301789 : Nat.Prime 10240359301789 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,11,5683,1950139])
    ⟨p2,p2,p3,p7,p11,p5683,p1950139,True.intro⟩ (by decide +kernel)

theorem p10240363429033 : Nat.Prime 10240363429033 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,11,59,61,10777787])
    ⟨p2,p2,p2,p3,p11,p59,p61,p10777787,True.intro⟩ (by decide +kernel)

theorem p10240372858577 : Nat.Prime 10240372858577 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,139,657783457])
    ⟨p2,p2,p2,p2,p7,p139,p657783457,True.intro⟩ (by decide +kernel)

theorem p10240379332969 : Nat.Prime 10240379332969 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,187463,2276089])
    ⟨p2,p2,p2,p3,p187463,p2276089,True.intro⟩ (by decide +kernel)

theorem p10240381795513 : Nat.Prime 10240381795513 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,11,17,67,137,331,751])
    ⟨p2,p2,p2,p3,p11,p17,p67,p137,p331,p751,True.intro⟩ (by decide +kernel)

theorem p10240381880497 : Nat.Prime 10240381880497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,71113763059])
    ⟨p2,p2,p2,p2,p3,p3,p71113763059,True.intro⟩ (by decide +kernel)

theorem p10240382025473 : Nat.Prime 10240382025473 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,29,1379361803])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p29,p1379361803,True.intro⟩ (by decide +kernel)

theorem p10240384008529 : Nat.Prime 10240384008529 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,2,2,2,3,3,79,8741,102983])
    ⟨p2,p2,p2,p2,p3,p3,p79,p8741,p102983,True.intro⟩ (by decide +kernel)

theorem p10240395842563 : Nat.Prime 10240395842563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706732640427])
    ⟨p2,p3,p1706732640427,True.intro⟩ (by decide +kernel)

theorem p10240396767371 : Nat.Prime 10240396767371 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,7,7,11,431,4408093])
    ⟨p2,p5,p7,p7,p11,p431,p4408093,True.intro⟩ (by decide +kernel)

theorem p10240396814171 : Nat.Prime 10240396814171 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,106433,9621449])
    ⟨p2,p5,p106433,p9621449,True.intro⟩ (by decide +kernel)

theorem p10240396816289 : Nat.Prime 10240396816289 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,101,3168439609])
    ⟨p2,p2,p2,p2,p2,p101,p3168439609,True.intro⟩ (by decide +kernel)

theorem p10240397188597 : Nat.Prime 10240397188597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,19,59,84583847])
    ⟨p2,p2,p3,p3,p3,p19,p59,p84583847,True.intro⟩ (by decide +kernel)

theorem p10240397327933 : Nat.Prime 10240397327933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560099331983])
    ⟨p2,p2,p2560099331983,True.intro⟩ (by decide +kernel)

theorem p10240397875717 : Nat.Prime 10240397875717 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,71,1543,7789531])
    ⟨p2,p2,p3,p71,p1543,p7789531,True.intro⟩ (by decide +kernel)

theorem p10240397971481 : Nat.Prime 10240397971481 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,256009949287])
    ⟨p2,p2,p2,p5,p256009949287,True.intro⟩ (by decide +kernel)

theorem p10240398078899 : Nat.Prime 10240398078899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,19,20729550767])
    ⟨p2,p13,p19,p20729550767,True.intro⟩ (by decide +kernel)

theorem p10240398314941 : Nat.Prime 10240398314941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,337,506448977])
    ⟨p2,p2,p3,p5,p337,p506448977,True.intro⟩ (by decide +kernel)

theorem p10240398407653 : Nat.Prime 10240398407653 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,61,1998516473])
    ⟨p2,p2,p3,p7,p61,p1998516473,True.intro⟩ (by decide +kernel)

theorem p10240398447259 : Nat.Prime 10240398447259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,243819010649])
    ⟨p2,p3,p7,p243819010649,True.intro⟩ (by decide +kernel)

theorem p10240398511249 : Nat.Prime 10240398511249 :=
  prime_packet (g:=31) (width:=45) (qs:=[2,2,2,2,3,213341635651])
    ⟨p2,p2,p2,p2,p3,p213341635651,True.intro⟩ (by decide +kernel)

theorem p10240398788051 : Nat.Prime 10240398788051 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,1031,198649831])
    ⟨p2,p5,p5,p1031,p198649831,True.intro⟩ (by decide +kernel)

theorem p10240399361089 : Nat.Prime 10240399361089 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,2,2,3,3,13,1367574701])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p13,p1367574701,True.intro⟩ (by decide +kernel)

theorem p10240399364131 : Nat.Prime 10240399364131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,13,709,3413,3617])
    ⟨p2,p3,p3,p5,p13,p709,p3413,p3617,True.intro⟩ (by decide +kernel)

theorem p10240400568241 : Nat.Prime 10240400568241 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,3,3,3,5,19,277,900803])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p19,p277,p900803,True.intro⟩ (by decide +kernel)

theorem p10240400710387 : Nat.Prime 10240400710387 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,11,1601,4614901])
    ⟨p2,p3,p3,p7,p11,p1601,p4614901,True.intro⟩ (by decide +kernel)

theorem p10240401421199 : Nat.Prime 10240401421199 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,13,393861593123])
    ⟨p2,p13,p393861593123,True.intro⟩ (by decide +kernel)

theorem p10240401470423 : Nat.Prime 10240401470423 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,544279,9407309])
    ⟨p2,p544279,p9407309,True.intro⟩ (by decide +kernel)

theorem p10240401524713 : Nat.Prime 10240401524713 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,37,11531983699])
    ⟨p2,p2,p2,p3,p37,p11531983699,True.intro⟩ (by decide +kernel)

theorem p10240401540851 : Nat.Prime 10240401540851 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,13,19,6053,136987])
    ⟨p2,p5,p5,p13,p19,p6053,p136987,True.intro⟩ (by decide +kernel)

theorem p10240401542863 : Nat.Prime 10240401542863 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,233,5813,1260113])
    ⟨p2,p3,p233,p5813,p1260113,True.intro⟩ (by decide +kernel)

theorem p10240401596479 : Nat.Prime 10240401596479 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706733599413])
    ⟨p2,p3,p1706733599413,True.intro⟩ (by decide +kernel)

theorem p10240401684551 : Nat.Prime 10240401684551 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,5,23,277,32146921])
    ⟨p2,p5,p5,p23,p277,p32146921,True.intro⟩ (by decide +kernel)

theorem p10240401913913 : Nat.Prime 10240401913913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,71,18028876609])
    ⟨p2,p2,p2,p71,p18028876609,True.intro⟩ (by decide +kernel)

theorem p10240401994831 : Nat.Prime 10240401994831 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,7,191,85102651])
    ⟨p2,p3,p3,p5,p7,p191,p85102651,True.intro⟩ (by decide +kernel)

theorem p10240402887557 : Nat.Prime 10240402887557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,503,569,8944927])
    ⟨p2,p2,p503,p569,p8944927,True.intro⟩ (by decide +kernel)

theorem p10240404092837 : Nat.Prime 10240404092837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,107,347,68951521])
    ⟨p2,p2,p107,p347,p68951521,True.intro⟩ (by decide +kernel)

theorem p10240404648533 : Nat.Prime 10240404648533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,89,28765181597])
    ⟨p2,p2,p89,p28765181597,True.intro⟩ (by decide +kernel)

theorem p10240405067369 : Nat.Prime 10240405067369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,367427,497689])
    ⟨p2,p2,p2,p7,p367427,p497689,True.intro⟩ (by decide +kernel)

theorem p10240405068589 : Nat.Prime 10240405068589 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,853367089049])
    ⟨p2,p2,p3,p853367089049,True.intro⟩ (by decide +kernel)

theorem p10240405084687 : Nat.Prime 10240405084687 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,23,229,46291849])
    ⟨p2,p3,p7,p23,p229,p46291849,True.intro⟩ (by decide +kernel)

theorem p10240405669061 : Nat.Prime 10240405669061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,24421,2995199])
    ⟨p2,p2,p5,p7,p24421,p2995199,True.intro⟩ (by decide +kernel)

theorem p10240408219463 : Nat.Prime 10240408219463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,47,6408265469])
    ⟨p2,p17,p47,p6408265469,True.intro⟩ (by decide +kernel)

theorem p10240417067311 : Nat.Prime 10240417067311 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,5,739,153968081])
    ⟨p2,p3,p3,p5,p739,p153968081,True.intro⟩ (by decide +kernel)

theorem p10240417454479 : Nat.Prime 10240417454479 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,3,3221,3833,138241])
    ⟨p2,p3,p3221,p3833,p138241,True.intro⟩ (by decide +kernel)

theorem p10240417464671 : Nat.Prime 10240417464671 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,181,227,727,34283])
    ⟨p2,p5,p181,p227,p727,p34283,True.intro⟩ (by decide +kernel)

theorem p10240417501229 : Nat.Prime 10240417501229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,24413,104866439])
    ⟨p2,p2,p24413,p104866439,True.intro⟩ (by decide +kernel)

theorem p10240417570921 : Nat.Prime 10240417570921 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,85336813091])
    ⟨p2,p2,p2,p3,p5,p85336813091,True.intro⟩ (by decide +kernel)

theorem p10240417819001 : Nat.Prime 10240417819001 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,5,67,152842057])
    ⟨p2,p2,p2,p5,p5,p5,p67,p152842057,True.intro⟩ (by decide +kernel)

theorem p10240417879771 : Nat.Prime 10240417879771 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,13,23,283,4034027])
    ⟨p2,p3,p5,p13,p23,p283,p4034027,True.intro⟩ (by decide +kernel)

theorem p10240418420957 : Nat.Prime 10240418420957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2377,3457,311551])
    ⟨p2,p2,p2377,p3457,p311551,True.intro⟩ (by decide +kernel)

theorem p10240418421109 : Nat.Prime 10240418421109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,139,2383,858769])
    ⟨p2,p2,p3,p3,p139,p2383,p858769,True.intro⟩ (by decide +kernel)

theorem p10240418542481 : Nat.Prime 10240418542481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,7,7,317,8240857])
    ⟨p2,p2,p2,p2,p5,p7,p7,p317,p8240857,True.intro⟩ (by decide +kernel)

theorem p10240418568539 : Nat.Prime 10240418568539 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120209284269])
    ⟨p2,p5120209284269,True.intro⟩ (by decide +kernel)

theorem p10240418738933 : Nat.Prime 10240418738933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,137,39569,472261])
    ⟨p2,p2,p137,p39569,p472261,True.intro⟩ (by decide +kernel)

theorem p10240418796229 : Nat.Prime 10240418796229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,23,389,31793459])
    ⟨p2,p2,p3,p3,p23,p389,p31793459,True.intro⟩ (by decide +kernel)

theorem p10240418798497 : Nat.Prime 10240418798497 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,3,3,35557009717])
    ⟨p2,p2,p2,p2,p2,p3,p3,p35557009717,True.intro⟩ (by decide +kernel)

theorem p10240418938367 : Nat.Prime 10240418938367 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,31,165168047393])
    ⟨p2,p31,p165168047393,True.intro⟩ (by decide +kernel)

theorem p10240419023239 : Nat.Prime 10240419023239 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,23,74205934951])
    ⟨p2,p3,p23,p74205934951,True.intro⟩ (by decide +kernel)

theorem p10240419253157 : Nat.Prime 10240419253157 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,73363,34896403])
    ⟨p2,p2,p73363,p34896403,True.intro⟩ (by decide +kernel)

theorem p10240419486149 : Nat.Prime 10240419486149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560104871537])
    ⟨p2,p2,p2560104871537,True.intro⟩ (by decide +kernel)

theorem p10240419595829 : Nat.Prime 10240419595829 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,17,19,101,127,617917])
    ⟨p2,p2,p17,p19,p101,p127,p617917,True.intro⟩ (by decide +kernel)

theorem p10240419597361 : Nat.Prime 10240419597361 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,5,911,46836899])
    ⟨p2,p2,p2,p2,p3,p5,p911,p46836899,True.intro⟩ (by decide +kernel)

theorem p10240419617357 : Nat.Prime 10240419617357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560104904339])
    ⟨p2,p2,p2560104904339,True.intro⟩ (by decide +kernel)

theorem p10240419622397 : Nat.Prime 10240419622397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,103,24855387433])
    ⟨p2,p2,p103,p24855387433,True.intro⟩ (by decide +kernel)

theorem p10240419767381 : Nat.Prime 10240419767381 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,11,23,191,283,37441])
    ⟨p2,p2,p5,p11,p23,p191,p283,p37441,True.intro⟩ (by decide +kernel)

theorem p10240419966059 : Nat.Prime 10240419966059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120209983029])
    ⟨p2,p5120209983029,True.intro⟩ (by decide +kernel)

theorem p10240419989809 : Nat.Prime 10240419989809 :=
  prime_packet (g:=34) (width:=45) (qs:=[2,2,2,2,3,3,10987,6472561])
    ⟨p2,p2,p2,p2,p3,p3,p10987,p6472561,True.intro⟩ (by decide +kernel)

theorem p10240419994333 : Nat.Prime 10240419994333 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,61,1271785891])
    ⟨p2,p2,p3,p11,p61,p1271785891,True.intro⟩ (by decide +kernel)

theorem p10240419994349 : Nat.Prime 10240419994349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,389,47857,137519])
    ⟨p2,p2,p389,p47857,p137519,True.intro⟩ (by decide +kernel)

theorem p10240419996197 : Nat.Prime 10240419996197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,19,10364797567])
    ⟨p2,p2,p13,p19,p10364797567,True.intro⟩ (by decide +kernel)

theorem p10240419997331 : Nat.Prime 10240419997331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1693,604868281])
    ⟨p2,p5,p1693,p604868281,True.intro⟩ (by decide +kernel)

theorem p10240419997433 : Nat.Prime 10240419997433 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,15199,84219521])
    ⟨p2,p2,p2,p15199,p84219521,True.intro⟩ (by decide +kernel)

theorem p10240420072369 : Nat.Prime 10240420072369 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,3,37,5766002293])
    ⟨p2,p2,p2,p2,p3,p37,p5766002293,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
