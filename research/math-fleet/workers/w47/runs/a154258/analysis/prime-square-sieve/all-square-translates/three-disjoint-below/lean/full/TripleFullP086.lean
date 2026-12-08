import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP032
import TripleFullP001
import TripleFullP002
import TripleFullP080
import TripleFullP030
import TripleFullP013
import TripleFullP068
import TripleFullP024
import TripleFullP009
import TripleFullP052
import TripleFullP065
import TripleFullP015
import TripleFullP035
import TripleFullP071
import TripleFullP055
import TripleFullP033
import TripleFullP021
import TripleFullP034
import TripleFullP037
import TripleFullP031
import TripleFullP007
import TripleFullP054
import TripleFullP006
import TripleFullP060
import TripleFullP022
import TripleFullP053
import TripleFullP040
import TripleFullP042
import TripleFullP081
import TripleFullP004
import TripleFullP014
import TripleFullP048
import TripleFullP066
import TripleFullP017
import TripleFullP038
import TripleFullP064
import TripleFullP018
import TripleFullP051
import TripleFullP023
import TripleFullP003
import TripleFullP008
import TripleFullP039
import TripleFullP062
import TripleFullP057
import TripleFullP026
import TripleFullP049
import TripleFullP069

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p7127443 : Nat.Prime 7127443 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,7,7,8081])
    ⟨p2,p3,p3,p7,p7,p8081,True.intro⟩ (by decide +kernel)

theorem p7128943 : Nat.Prime 7128943 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,23,51659])
    ⟨p2,p3,p23,p51659,True.intro⟩ (by decide +kernel)

theorem p7129159 : Nat.Prime 7129159 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,733,1621])
    ⟨p2,p3,p733,p1621,True.intro⟩ (by decide +kernel)

theorem p7136807 : Nat.Prime 7136807 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3568403])
    ⟨p2,p3568403,True.intro⟩ (by decide +kernel)

theorem p7142419 : Nat.Prime 7142419 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,3,44089])
    ⟨p2,p3,p3,p3,p3,p44089,True.intro⟩ (by decide +kernel)

theorem p7143049 : Nat.Prime 7143049 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,2,2,3,3,11,29,311])
    ⟨p2,p2,p2,p3,p3,p11,p29,p311,True.intro⟩ (by decide +kernel)

theorem p7150799 : Nat.Prime 7150799 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,313,11423])
    ⟨p2,p313,p11423,True.intro⟩ (by decide +kernel)

theorem p7153673 : Nat.Prime 7153673 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,894209])
    ⟨p2,p2,p2,p894209,True.intro⟩ (by decide +kernel)

theorem p7155037 : Nat.Prime 7155037 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,3,3,7,28393])
    ⟨p2,p2,p3,p3,p7,p28393,True.intro⟩ (by decide +kernel)

theorem p7155649 : Nat.Prime 7155649 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,2,2,2,2,2,3,3,3,41,101])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p41,p101,True.intro⟩ (by decide +kernel)

theorem p7172201 : Nat.Prime 7172201 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,5,5,7,47,109])
    ⟨p2,p2,p2,p5,p5,p7,p47,p109,True.intro⟩ (by decide +kernel)

theorem p7181017 : Nat.Prime 7181017 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,547,547])
    ⟨p2,p2,p2,p3,p547,p547,True.intro⟩ (by decide +kernel)

theorem p7181039 : Nat.Prime 7181039 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,17,29,7283])
    ⟨p2,p17,p29,p7283,True.intro⟩ (by decide +kernel)

theorem p7205753 : Nat.Prime 7205753 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,900719])
    ⟨p2,p2,p2,p900719,True.intro⟩ (by decide +kernel)

theorem p7208491 : Nat.Prime 7208491 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,5,240283])
    ⟨p2,p3,p5,p240283,True.intro⟩ (by decide +kernel)

theorem p7234211 : Nat.Prime 7234211 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,5,723421])
    ⟨p2,p5,p723421,True.intro⟩ (by decide +kernel)

theorem p7240097 : Nat.Prime 7240097 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,17,13309])
    ⟨p2,p2,p2,p2,p2,p17,p13309,True.intro⟩ (by decide +kernel)

theorem p7244243 : Nat.Prime 7244243 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3622121])
    ⟨p2,p3622121,True.intro⟩ (by decide +kernel)

theorem p7251311 : Nat.Prime 7251311 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,11,65921])
    ⟨p2,p5,p11,p65921,True.intro⟩ (by decide +kernel)

theorem p7271513 : Nat.Prime 7271513 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,17,127,421])
    ⟨p2,p2,p2,p17,p127,p421,True.intro⟩ (by decide +kernel)

theorem p7273759 : Nat.Prime 7273759 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,1212293])
    ⟨p2,p3,p1212293,True.intro⟩ (by decide +kernel)

theorem p7275769 : Nat.Prime 7275769 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,2,2,3,303157])
    ⟨p2,p2,p2,p3,p303157,True.intro⟩ (by decide +kernel)

theorem p7282003 : Nat.Prime 7282003 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,7,13,13337])
    ⟨p2,p3,p7,p13,p13337,True.intro⟩ (by decide +kernel)

theorem p7289479 : Nat.Prime 7289479 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,7,57853])
    ⟨p2,p3,p3,p7,p57853,True.intro⟩ (by decide +kernel)

theorem p7301423 : Nat.Prime 7301423 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,163,22397])
    ⟨p2,p163,p22397,True.intro⟩ (by decide +kernel)

theorem p7313759 : Nat.Prime 7313759 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,59,61981])
    ⟨p2,p59,p61981,True.intro⟩ (by decide +kernel)

theorem p7321943 : Nat.Prime 7321943 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,47,77893])
    ⟨p2,p47,p77893,True.intro⟩ (by decide +kernel)

theorem p7351189 : Nat.Prime 7351189 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,3,13,47123])
    ⟨p2,p2,p3,p13,p47123,True.intro⟩ (by decide +kernel)

theorem p7352063 : Nat.Prime 7352063 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,643,5717])
    ⟨p2,p643,p5717,True.intro⟩ (by decide +kernel)

theorem p7352099 : Nat.Prime 7352099 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,13,282773])
    ⟨p2,p13,p282773,True.intro⟩ (by decide +kernel)

theorem p7367021 : Nat.Prime 7367021 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,479,769])
    ⟨p2,p2,p5,p479,p769,True.intro⟩ (by decide +kernel)

theorem p7368527 : Nat.Prime 7368527 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,11,67,4999])
    ⟨p2,p11,p67,p4999,True.intro⟩ (by decide +kernel)

theorem p7368689 : Nat.Prime 7368689 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,460543])
    ⟨p2,p2,p2,p2,p460543,True.intro⟩ (by decide +kernel)

theorem p7381067 : Nat.Prime 7381067 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,7,11,41,167])
    ⟨p2,p7,p7,p11,p41,p167,True.intro⟩ (by decide +kernel)

theorem p7386089 : Nat.Prime 7386089 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,37,24953])
    ⟨p2,p2,p2,p37,p24953,True.intro⟩ (by decide +kernel)

theorem p7394549 : Nat.Prime 7394549 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,7,264091])
    ⟨p2,p2,p7,p264091,True.intro⟩ (by decide +kernel)

theorem p7397777 : Nat.Prime 7397777 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,462361])
    ⟨p2,p2,p2,p2,p462361,True.intro⟩ (by decide +kernel)

theorem p7406753 : Nat.Prime 7406753 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,231461])
    ⟨p2,p2,p2,p2,p2,p231461,True.intro⟩ (by decide +kernel)

theorem p7417261 : Nat.Prime 7417261 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,3,3,5,89,463])
    ⟨p2,p2,p3,p3,p5,p89,p463,True.intro⟩ (by decide +kernel)

theorem p7417577 : Nat.Prime 7417577 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,17,54541])
    ⟨p2,p2,p2,p17,p54541,True.intro⟩ (by decide +kernel)

theorem p7419169 : Nat.Prime 7419169 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2,2,2,2,3,3,3,31,277])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p31,p277,True.intro⟩ (by decide +kernel)

theorem p7427921 : Nat.Prime 7427921 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,5,92849])
    ⟨p2,p2,p2,p2,p5,p92849,True.intro⟩ (by decide +kernel)

theorem p7461029 : Nat.Prime 7461029 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,17,109721])
    ⟨p2,p2,p17,p109721,True.intro⟩ (by decide +kernel)

theorem p7481759 : Nat.Prime 7481759 :=
  prime_packet (g:=31) (width:=24) (qs:=[2,3740879])
    ⟨p2,p3740879,True.intro⟩ (by decide +kernel)

theorem p7483981 : Nat.Prime 7483981 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,3,5,7,103,173])
    ⟨p2,p2,p3,p5,p7,p103,p173,True.intro⟩ (by decide +kernel)

theorem p7486393 : Nat.Prime 7486393 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,17,59,311])
    ⟨p2,p2,p2,p3,p17,p59,p311,True.intro⟩ (by decide +kernel)

theorem p7493329 : Nat.Prime 7493329 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,2,2,3,3,17,3061])
    ⟨p2,p2,p2,p2,p3,p3,p17,p3061,True.intro⟩ (by decide +kernel)

theorem p7510201 : Nat.Prime 7510201 :=
  prime_packet (g:=22) (width:=24) (qs:=[2,2,2,3,5,5,12517])
    ⟨p2,p2,p2,p3,p5,p5,p12517,True.intro⟩ (by decide +kernel)

theorem p7513391 : Nat.Prime 7513391 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,43,101,173])
    ⟨p2,p5,p43,p101,p173,True.intro⟩ (by decide +kernel)

theorem p7522159 : Nat.Prime 7522159 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,7,179099])
    ⟨p2,p3,p7,p179099,True.intro⟩ (by decide +kernel)

theorem p7522327 : Nat.Prime 7522327 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,7,227,263])
    ⟨p2,p3,p3,p7,p227,p263,True.intro⟩ (by decide +kernel)

theorem p7533571 : Nat.Prime 7533571 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,3,5,11,37,617])
    ⟨p2,p3,p5,p11,p37,p617,True.intro⟩ (by decide +kernel)

theorem p7534391 : Nat.Prime 7534391 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,5,753439])
    ⟨p2,p5,p753439,True.intro⟩ (by decide +kernel)

theorem p7551461 : Nat.Prime 7551461 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,5,7,53939])
    ⟨p2,p2,p5,p7,p53939,True.intro⟩ (by decide +kernel)

theorem p7552387 : Nat.Prime 7552387 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,17,19,433])
    ⟨p2,p3,p3,p3,p17,p19,p433,True.intro⟩ (by decide +kernel)

theorem p7554277 : Nat.Prime 7554277 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,3,3,113,619])
    ⟨p2,p2,p3,p3,p3,p113,p619,True.intro⟩ (by decide +kernel)

theorem p7554311 : Nat.Prime 7554311 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,47,16073])
    ⟨p2,p5,p47,p16073,True.intro⟩ (by decide +kernel)

theorem p7561633 : Nat.Prime 7561633 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,2,2,2,2,3,13,73,83])
    ⟨p2,p2,p2,p2,p2,p3,p13,p73,p83,True.intro⟩ (by decide +kernel)

theorem p7573801 : Nat.Prime 7573801 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,2,2,3,5,5,13,971])
    ⟨p2,p2,p2,p3,p5,p5,p13,p971,True.intro⟩ (by decide +kernel)

theorem p7587191 : Nat.Prime 7587191 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,5,13,58363])
    ⟨p2,p5,p13,p58363,True.intro⟩ (by decide +kernel)

theorem p7597531 : Nat.Prime 7597531 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,3,3,3,5,19,1481])
    ⟨p2,p3,p3,p3,p5,p19,p1481,True.intro⟩ (by decide +kernel)

theorem p7618607 : Nat.Prime 7618607 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,47,81049])
    ⟨p2,p47,p81049,True.intro⟩ (by decide +kernel)

theorem p7635757 : Nat.Prime 7635757 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,636313])
    ⟨p2,p2,p3,p636313,True.intro⟩ (by decide +kernel)

theorem p7636999 : Nat.Prime 7636999 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,1272833])
    ⟨p2,p3,p1272833,True.intro⟩ (by decide +kernel)

theorem p7638601 : Nat.Prime 7638601 :=
  prime_packet (g:=14) (width:=24) (qs:=[2,2,2,3,5,5,29,439])
    ⟨p2,p2,p2,p3,p5,p5,p29,p439,True.intro⟩ (by decide +kernel)

theorem p7644551 : Nat.Prime 7644551 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,5,5,47,3253])
    ⟨p2,p5,p5,p47,p3253,True.intro⟩ (by decide +kernel)

theorem p7661989 : Nat.Prime 7661989 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,331,643])
    ⟨p2,p2,p3,p3,p331,p643,True.intro⟩ (by decide +kernel)

theorem p7670771 : Nat.Prime 7670771 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,5,43,17839])
    ⟨p2,p5,p43,p17839,True.intro⟩ (by decide +kernel)

theorem p7681789 : Nat.Prime 7681789 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,213383])
    ⟨p2,p2,p3,p3,p213383,True.intro⟩ (by decide +kernel)

theorem p7681969 : Nat.Prime 7681969 :=
  prime_packet (g:=38) (width:=24) (qs:=[2,2,2,2,3,3,7,7621])
    ⟨p2,p2,p2,p2,p3,p3,p7,p7621,True.intro⟩ (by decide +kernel)

theorem p7697803 : Nat.Prime 7697803 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,7,7,26183])
    ⟨p2,p3,p7,p7,p26183,True.intro⟩ (by decide +kernel)

theorem p7705741 : Nat.Prime 7705741 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,5,7,7,2621])
    ⟨p2,p2,p3,p5,p7,p7,p2621,True.intro⟩ (by decide +kernel)

theorem p7718177 : Nat.Prime 7718177 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,29,8317])
    ⟨p2,p2,p2,p2,p2,p29,p8317,True.intro⟩ (by decide +kernel)

theorem p7721293 : Nat.Prime 7721293 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,103,6247])
    ⟨p2,p2,p3,p103,p6247,True.intro⟩ (by decide +kernel)

theorem p7725149 : Nat.Prime 7725149 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,23,83969])
    ⟨p2,p2,p23,p83969,True.intro⟩ (by decide +kernel)

theorem p7753583 : Nat.Prime 7753583 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,53,193,379])
    ⟨p2,p53,p193,p379,True.intro⟩ (by decide +kernel)

theorem p7755521 : Nat.Prime 7755521 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,2,2,2,5,73,83])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p73,p83,True.intro⟩ (by decide +kernel)

theorem p7761493 : Nat.Prime 7761493 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,167,1291])
    ⟨p2,p2,p3,p3,p167,p1291,True.intro⟩ (by decide +kernel)

theorem p7776203 : Nat.Prime 7776203 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,7,79349])
    ⟨p2,p7,p7,p79349,True.intro⟩ (by decide +kernel)

theorem p7781453 : Nat.Prime 7781453 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,7,23,43,281])
    ⟨p2,p2,p7,p23,p43,p281,True.intro⟩ (by decide +kernel)

theorem p7787803 : Nat.Prime 7787803 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,11,11,17,631])
    ⟨p2,p3,p11,p11,p17,p631,True.intro⟩ (by decide +kernel)

theorem p7789531 : Nat.Prime 7789531 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,5,7,7,7,757])
    ⟨p2,p3,p5,p7,p7,p7,p757,True.intro⟩ (by decide +kernel)

theorem p7791911 : Nat.Prime 7791911 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,7,157,709])
    ⟨p2,p5,p7,p157,p709,True.intro⟩ (by decide +kernel)

theorem p7796401 : Nat.Prime 7796401 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2,2,2,3,5,5,73,89])
    ⟨p2,p2,p2,p2,p3,p5,p5,p73,p89,True.intro⟩ (by decide +kernel)

theorem p7799303 : Nat.Prime 7799303 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,7,557093])
    ⟨p2,p7,p557093,True.intro⟩ (by decide +kernel)

theorem p7802161 : Nat.Prime 7802161 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,2,2,3,5,19,29,59])
    ⟨p2,p2,p2,p2,p3,p5,p19,p29,p59,True.intro⟩ (by decide +kernel)

theorem p7820821 : Nat.Prime 7820821 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,3,5,7,2069])
    ⟨p2,p2,p3,p3,p3,p5,p7,p2069,True.intro⟩ (by decide +kernel)

theorem p7827227 : Nat.Prime 7827227 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,11,355783])
    ⟨p2,p11,p355783,True.intro⟩ (by decide +kernel)

theorem p7828939 : Nat.Prime 7828939 :=
  prime_packet (g:=14) (width:=24) (qs:=[2,3,3,13,33457])
    ⟨p2,p3,p3,p13,p33457,True.intro⟩ (by decide +kernel)

theorem p7830611 : Nat.Prime 7830611 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,5,283,2767])
    ⟨p2,p5,p283,p2767,True.intro⟩ (by decide +kernel)

theorem p7860361 : Nat.Prime 7860361 :=
  prime_packet (g:=14) (width:=24) (qs:=[2,2,2,3,5,31,2113])
    ⟨p2,p2,p2,p3,p5,p31,p2113,True.intro⟩ (by decide +kernel)

theorem p7873699 : Nat.Prime 7873699 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,7,187469])
    ⟨p2,p3,p7,p187469,True.intro⟩ (by decide +kernel)

theorem p7914307 : Nat.Prime 7914307 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,179,7369])
    ⟨p2,p3,p179,p7369,True.intro⟩ (by decide +kernel)

theorem p7925977 : Nat.Prime 7925977 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,2,3,3,110083])
    ⟨p2,p2,p2,p3,p3,p110083,True.intro⟩ (by decide +kernel)

theorem p7929017 : Nat.Prime 7929017 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,991127])
    ⟨p2,p2,p2,p991127,True.intro⟩ (by decide +kernel)

theorem p7930463 : Nat.Prime 7930463 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3965231])
    ⟨p2,p3965231,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
