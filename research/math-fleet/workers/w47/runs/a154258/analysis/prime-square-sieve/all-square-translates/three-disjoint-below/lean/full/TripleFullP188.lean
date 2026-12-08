import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP060
import TripleFullP038
import TripleFullP139
import TripleFullP023
import TripleFullP052
import TripleFullP010
import TripleFullP081
import TripleFullP014
import TripleFullP085
import TripleFullP113
import TripleFullP056
import TripleFullP057
import TripleFullP001
import TripleFullP006
import TripleFullP046
import TripleFullP035
import TripleFullP134
import TripleFullP053
import TripleFullP093
import TripleFullP103
import TripleFullP072
import TripleFullP076
import TripleFullP133
import TripleFullP003
import TripleFullP015
import TripleFullP030
import TripleFullP041
import TripleFullP115
import TripleFullP122
import TripleFullP029
import TripleFullP048
import TripleFullP075
import TripleFullP061
import TripleFullP013
import TripleFullP091
import TripleFullP031
import TripleFullP142
import TripleFullP005
import TripleFullP017
import TripleFullP021
import TripleFullP117
import TripleFullP019
import TripleFullP007
import TripleFullP071
import TripleFullP083
import TripleFullP135
import TripleFullP077
import TripleFullP130
import TripleFullP132
import TripleFullP108
import TripleFullP094
import TripleFullP088
import TripleFullP131
import TripleFullP138
import TripleFullP074
import TripleFullP099
import TripleFullP012
import TripleFullP045
import TripleFullP049
import TripleFullP004
import TripleFullP069
import TripleFullP118
import TripleFullP098
import TripleFullP089
import TripleFullP136
import TripleFullP128
import TripleFullP090
import TripleFullP058
import TripleFullP016
import TripleFullP040
import TripleFullP107
import TripleFullP028
import TripleFullP086
import TripleFullP101
import TripleFullP124
import TripleFullP008
import TripleFullP037
import TripleFullP062
import TripleFullP140

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240325604059 : Nat.Prime 10240325604059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,29,29,1213,456283])
    ⟨p2,p11,p29,p29,p1213,p456283,True.intro⟩ (by decide +kernel)

theorem p10240325609009 : Nat.Prime 10240325609009 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,53,83,167,79201])
    ⟨p2,p2,p2,p2,p11,p53,p83,p167,p79201,True.intro⟩ (by decide +kernel)

theorem p10240325624443 : Nat.Prime 10240325624443 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706720937407])
    ⟨p2,p3,p1706720937407,True.intro⟩ (by decide +kernel)

theorem p10240325624857 : Nat.Prime 10240325624857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,67,25939,245513])
    ⟨p2,p2,p2,p3,p67,p25939,p245513,True.intro⟩ (by decide +kernel)

theorem p10240325627731 : Nat.Prime 10240325627731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,11,8231,3770051])
    ⟨p2,p3,p5,p11,p8231,p3770051,True.intro⟩ (by decide +kernel)

theorem p10240325632763 : Nat.Prime 10240325632763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,67,12007,6364649])
    ⟨p2,p67,p12007,p6364649,True.intro⟩ (by decide +kernel)

theorem p10240325645531 : Nat.Prime 10240325645531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1531,668865163])
    ⟨p2,p5,p1531,p668865163,True.intro⟩ (by decide +kernel)

theorem p10240325666297 : Nat.Prime 10240325666297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,324529,358573])
    ⟨p2,p2,p2,p11,p324529,p358573,True.intro⟩ (by decide +kernel)

theorem p10240325691941 : Nat.Prime 10240325691941 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,709,4789,150797])
    ⟨p2,p2,p5,p709,p4789,p150797,True.intro⟩ (by decide +kernel)

theorem p10240325712689 : Nat.Prime 10240325712689 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,769,12343,67429])
    ⟨p2,p2,p2,p2,p769,p12343,p67429,True.intro⟩ (by decide +kernel)

theorem p10240325712893 : Nat.Prime 10240325712893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,232734675293])
    ⟨p2,p2,p11,p232734675293,True.intro⟩ (by decide +kernel)

theorem p10240325742503 : Nat.Prime 10240325742503 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,258131,19835521])
    ⟨p2,p258131,p19835521,True.intro⟩ (by decide +kernel)

theorem p10240325743723 : Nat.Prime 10240325743723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,29,383,433,354877])
    ⟨p2,p3,p29,p383,p433,p354877,True.intro⟩ (by decide +kernel)

theorem p10240325745281 : Nat.Prime 10240325745281 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,5,167,95811431])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p167,p95811431,True.intro⟩ (by decide +kernel)

theorem p10240325746241 : Nat.Prime 10240325746241 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,5,17,19,73,1357183])
    ⟨p2,p2,p2,p2,p2,p2,p5,p17,p19,p73,p1357183,True.intro⟩ (by decide +kernel)

theorem p10240325746789 : Nat.Prime 10240325746789 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,37,83,131,2121199])
    ⟨p2,p2,p3,p37,p83,p131,p2121199,True.intro⟩ (by decide +kernel)

theorem p10240325754161 : Nat.Prime 10240325754161 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,5,128004071927])
    ⟨p2,p2,p2,p2,p5,p128004071927,True.intro⟩ (by decide +kernel)

theorem p10240325754541 : Nat.Prime 10240325754541 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,7,857,2089,13619])
    ⟨p2,p2,p3,p5,p7,p857,p2089,p13619,True.intro⟩ (by decide +kernel)

theorem p10240325756033 : Nat.Prime 10240325756033 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,17,46337,101561])
    ⟨p2,p2,p2,p2,p2,p2,p2,p17,p46337,p101561,True.intro⟩ (by decide +kernel)

theorem p10240325766707 : Nat.Prime 10240325766707 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,727,1006123577])
    ⟨p2,p7,p727,p1006123577,True.intro⟩ (by decide +kernel)

theorem p10240325789591 : Nat.Prime 10240325789591 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,5,13,17,4633631579])
    ⟨p2,p5,p13,p17,p4633631579,True.intro⟩ (by decide +kernel)

theorem p10240325800501 : Nat.Prime 10240325800501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,5,223,743,41203])
    ⟨p2,p2,p3,p5,p5,p5,p223,p743,p41203,True.intro⟩ (by decide +kernel)

theorem p10240325800553 : Nat.Prime 10240325800553 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,73,96493,181721])
    ⟨p2,p2,p2,p73,p96493,p181721,True.intro⟩ (by decide +kernel)

theorem p10240325800763 : Nat.Prime 10240325800763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,53,89,563,1928011])
    ⟨p2,p53,p89,p563,p1928011,True.intro⟩ (by decide +kernel)

theorem p10240325807263 : Nat.Prime 10240325807263 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1627,2129,492719])
    ⟨p2,p3,p1627,p2129,p492719,True.intro⟩ (by decide +kernel)

theorem p10240325834087 : Nat.Prime 10240325834087 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,29,11491,15364837])
    ⟨p2,p29,p11491,p15364837,True.intro⟩ (by decide +kernel)

theorem p10240325836121 : Nat.Prime 10240325836121 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,59,227,389,49139])
    ⟨p2,p2,p2,p5,p59,p227,p389,p49139,True.intro⟩ (by decide +kernel)

theorem p10240325881607 : Nat.Prime 10240325881607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120162940803])
    ⟨p2,p5120162940803,True.intro⟩ (by decide +kernel)

theorem p10240325885519 : Nat.Prime 10240325885519 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5120162942759])
    ⟨p2,p5120162942759,True.intro⟩ (by decide +kernel)

theorem p10240325888267 : Nat.Prime 10240325888267 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120162944133])
    ⟨p2,p5120162944133,True.intro⟩ (by decide +kernel)

theorem p10240325888393 : Nat.Prime 10240325888393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,3617,15889,22273])
    ⟨p2,p2,p2,p3617,p15889,p22273,True.intro⟩ (by decide +kernel)

theorem p10240325889527 : Nat.Prime 10240325889527 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,41,71,1758901733])
    ⟨p2,p41,p71,p1758901733,True.intro⟩ (by decide +kernel)

theorem p10240325889553 : Nat.Prime 10240325889553 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,3,11,19319,334637])
    ⟨p2,p2,p2,p2,p3,p3,p11,p19319,p334637,True.intro⟩ (by decide +kernel)

theorem p10240325891629 : Nat.Prime 10240325891629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,19,5333,1203121])
    ⟨p2,p2,p3,p7,p19,p5333,p1203121,True.intro⟩ (by decide +kernel)

theorem p10240325894977 : Nat.Prime 10240325894977 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,10939,4875677])
    ⟨p2,p2,p2,p2,p2,p2,p3,p10939,p4875677,True.intro⟩ (by decide +kernel)

theorem p10240325896289 : Nat.Prime 10240325896289 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320010184259])
    ⟨p2,p2,p2,p2,p2,p320010184259,True.intro⟩ (by decide +kernel)

theorem p10240325896357 : Nat.Prime 10240325896357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284453497121])
    ⟨p2,p2,p3,p3,p284453497121,True.intro⟩ (by decide +kernel)

theorem p10240325897449 : Nat.Prime 10240325897449 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,593,719528239])
    ⟨p2,p2,p2,p3,p593,p719528239,True.intro⟩ (by decide +kernel)

theorem p10240325902889 : Nat.Prime 10240325902889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280040737861])
    ⟨p2,p2,p2,p1280040737861,True.intro⟩ (by decide +kernel)

theorem p10240325917301 : Nat.Prime 10240325917301 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,79,599,2164013])
    ⟨p2,p2,p5,p5,p79,p599,p2164013,True.intro⟩ (by decide +kernel)

theorem p10240325929849 : Nat.Prime 10240325929849 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,7,60954321011])
    ⟨p2,p2,p2,p3,p7,p60954321011,True.intro⟩ (by decide +kernel)

theorem p10240325931779 : Nat.Prime 10240325931779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,53,5682755789])
    ⟨p2,p17,p53,p5682755789,True.intro⟩ (by decide +kernel)

theorem p10240325934973 : Nat.Prime 10240325934973 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,121908642083])
    ⟨p2,p2,p3,p7,p121908642083,True.intro⟩ (by decide +kernel)

theorem p10240325935921 : Nat.Prime 10240325935921 :=
  prime_packet (g:=34) (width:=45) (qs:=[2,2,2,2,3,3,3,5,4740891637])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p4740891637,True.intro⟩ (by decide +kernel)

theorem p10240325938649 : Nat.Prime 10240325938649 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,98464672487])
    ⟨p2,p2,p2,p13,p98464672487,True.intro⟩ (by decide +kernel)

theorem p10240325943647 : Nat.Prime 10240325943647 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,41,503,248274401])
    ⟨p2,p41,p503,p248274401,True.intro⟩ (by decide +kernel)

theorem p10240325943817 : Nat.Prime 10240325943817 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,351959,1212301])
    ⟨p2,p2,p2,p3,p351959,p1212301,True.intro⟩ (by decide +kernel)

theorem p10240325949401 : Nat.Prime 10240325949401 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,5,37,59,23454709])
    ⟨p2,p2,p2,p5,p5,p37,p59,p23454709,True.intro⟩ (by decide +kernel)

theorem p10240325960363 : Nat.Prime 10240325960363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222615781747])
    ⟨p2,p23,p222615781747,True.intro⟩ (by decide +kernel)

theorem p10240325965981 : Nat.Prime 10240325965981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,11,5171881801])
    ⟨p2,p2,p3,p3,p5,p11,p5171881801,True.intro⟩ (by decide +kernel)

theorem p10240325996947 : Nat.Prime 10240325996947 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,41,41,193,5260627])
    ⟨p2,p3,p41,p41,p193,p5260627,True.intro⟩ (by decide +kernel)

theorem p10240325996951 : Nat.Prime 10240325996951 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,5,7,29,83,139,157,557])
    ⟨p2,p5,p5,p7,p29,p83,p139,p157,p557,True.intro⟩ (by decide +kernel)

theorem p10240326009799 : Nat.Prime 10240326009799 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,1257241,1357513])
    ⟨p2,p3,p1257241,p1357513,True.intro⟩ (by decide +kernel)

theorem p10240326010037 : Nat.Prime 10240326010037 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,101,127,10504493])
    ⟨p2,p2,p19,p101,p127,p10504493,True.intro⟩ (by decide +kernel)

theorem p10240326012799 : Nat.Prime 10240326012799 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,81272428673])
    ⟨p2,p3,p3,p7,p81272428673,True.intro⟩ (by decide +kernel)

theorem p10240326017711 : Nat.Prime 10240326017711 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,1024032601771])
    ⟨p2,p5,p1024032601771,True.intro⟩ (by decide +kernel)

theorem p10240326019559 : Nat.Prime 10240326019559 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,157,19853,1642699])
    ⟨p2,p157,p19853,p1642699,True.intro⟩ (by decide +kernel)

theorem p10240326022601 : Nat.Prime 10240326022601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,23,983,2264657])
    ⟨p2,p2,p2,p5,p5,p23,p983,p2264657,True.intro⟩ (by decide +kernel)

theorem p10240326023737 : Nat.Prime 10240326023737 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,1601,266508589])
    ⟨p2,p2,p2,p3,p1601,p266508589,True.intro⟩ (by decide +kernel)

theorem p10240326023761 : Nat.Prime 10240326023761 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,5,7,41,49556359])
    ⟨p2,p2,p2,p2,p3,p3,p5,p7,p41,p49556359,True.intro⟩ (by decide +kernel)

theorem p10240326025607 : Nat.Prime 10240326025607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,97,52785185699])
    ⟨p2,p97,p52785185699,True.intro⟩ (by decide +kernel)

theorem p10240326026761 : Nat.Prime 10240326026761 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,2,2,3,5,61,10303,135781])
    ⟨p2,p2,p2,p3,p5,p61,p10303,p135781,True.intro⟩ (by decide +kernel)

theorem p10240326029683 : Nat.Prime 10240326029683 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,19,23203,184351])
    ⟨p2,p3,p3,p7,p19,p23203,p184351,True.intro⟩ (by decide +kernel)

theorem p10240326030061 : Nat.Prime 10240326030061 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,5,7,37,3313,66301])
    ⟨p2,p2,p3,p3,p5,p7,p37,p3313,p66301,True.intro⟩ (by decide +kernel)

theorem p10240326030439 : Nat.Prime 10240326030439 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,101,809,994657])
    ⟨p2,p3,p3,p7,p101,p809,p994657,True.intro⟩ (by decide +kernel)

theorem p10240326030547 : Nat.Prime 10240326030547 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,257,2213645921])
    ⟨p2,p3,p3,p257,p2213645921,True.intro⟩ (by decide +kernel)

theorem p10240326030563 : Nat.Prime 10240326030563 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,47,2531,43042133])
    ⟨p2,p47,p2531,p43042133,True.intro⟩ (by decide +kernel)

theorem p10240326030709 : Nat.Prime 10240326030709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,19,367,40793561])
    ⟨p2,p2,p3,p3,p19,p367,p40793561,True.intro⟩ (by decide +kernel)

theorem p10240326030733 : Nat.Prime 10240326030733 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,11393,10700311])
    ⟨p2,p2,p3,p7,p11393,p10700311,True.intro⟩ (by decide +kernel)

theorem p10240326031513 : Nat.Prime 10240326031513 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,426680251313])
    ⟨p2,p2,p2,p3,p426680251313,True.intro⟩ (by decide +kernel)

theorem p10240326031801 : Nat.Prime 10240326031801 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,5,23,23,31,1040747])
    ⟨p2,p2,p2,p3,p5,p5,p23,p23,p31,p1040747,True.intro⟩ (by decide +kernel)

theorem p10240326032159 : Nat.Prime 10240326032159 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,181,28288193459])
    ⟨p2,p181,p28288193459,True.intro⟩ (by decide +kernel)

theorem p10240326033293 : Nat.Prime 10240326033293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134741132017])
    ⟨p2,p2,p19,p134741132017,True.intro⟩ (by decide +kernel)

theorem p10240326033529 : Nat.Prime 10240326033529 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,197,2165889601])
    ⟨p2,p2,p2,p3,p197,p2165889601,True.intro⟩ (by decide +kernel)

theorem p10240326047771 : Nat.Prime 10240326047771 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,13,19,43,13773691])
    ⟨p2,p5,p7,p13,p19,p43,p13773691,True.intro⟩ (by decide +kernel)

theorem p10240326048221 : Nat.Prime 10240326048221 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,317,1615193383])
    ⟨p2,p2,p5,p317,p1615193383,True.intro⟩ (by decide +kernel)

theorem p10240326049313 : Nat.Prime 10240326049313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320010189041])
    ⟨p2,p2,p2,p2,p2,p320010189041,True.intro⟩ (by decide +kernel)

theorem p10240326050627 : Nat.Prime 10240326050627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,149,4909072891])
    ⟨p2,p7,p149,p4909072891,True.intro⟩ (by decide +kernel)

theorem p10240326051287 : Nat.Prime 10240326051287 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,394897,12965819])
    ⟨p2,p394897,p12965819,True.intro⟩ (by decide +kernel)

theorem p10240326051457 : Nat.Prime 10240326051457 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,2,3,19,14633,95917])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p19,p14633,p95917,True.intro⟩ (by decide +kernel)

theorem p10240326052211 : Nat.Prime 10240326052211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,4363,234708367])
    ⟨p2,p5,p4363,p234708367,True.intro⟩ (by decide +kernel)

theorem p10240326052813 : Nat.Prime 10240326052813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,38603,7368689])
    ⟨p2,p2,p3,p3,p38603,p7368689,True.intro⟩ (by decide +kernel)

theorem p10240326055417 : Nat.Prime 10240326055417 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426680252309])
    ⟨p2,p2,p2,p3,p426680252309,True.intro⟩ (by decide +kernel)

theorem p10240326059149 : Nat.Prime 10240326059149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,31605944627])
    ⟨p2,p2,p3,p3,p3,p3,p31605944627,True.intro⟩ (by decide +kernel)

theorem p10240326059209 : Nat.Prime 10240326059209 :=
  prime_packet (g:=97) (width:=45) (qs:=[2,2,2,3,7,19,43,74607493])
    ⟨p2,p2,p2,p3,p7,p19,p43,p74607493,True.intro⟩ (by decide +kernel)

theorem p10240326060259 : Nat.Prime 10240326060259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,31,7865073779])
    ⟨p2,p3,p7,p31,p7865073779,True.intro⟩ (by decide +kernel)

theorem p10240326064223 : Nat.Prime 10240326064223 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,6079,11071,76079])
    ⟨p2,p6079,p11071,p76079,True.intro⟩ (by decide +kernel)

theorem p10240326068927 : Nat.Prime 10240326068927 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,43,167,713015323])
    ⟨p2,p43,p167,p713015323,True.intro⟩ (by decide +kernel)

theorem p10240326070883 : Nat.Prime 10240326070883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,131,2003,19513337])
    ⟨p2,p131,p2003,p19513337,True.intro⟩ (by decide +kernel)

theorem p10240326075713 : Nat.Prime 10240326075713 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,107,631,2369849])
    ⟨p2,p2,p2,p2,p2,p2,p107,p631,p2369849,True.intro⟩ (by decide +kernel)

theorem p10240326076933 : Nat.Prime 10240326076933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,7,7,29,383,522659])
    ⟨p2,p2,p3,p3,p7,p7,p29,p383,p522659,True.intro⟩ (by decide +kernel)

theorem p10240326083387 : Nat.Prime 10240326083387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,251,617,4723097])
    ⟨p2,p7,p251,p617,p4723097,True.intro⟩ (by decide +kernel)

theorem p10240326084607 : Nat.Prime 10240326084607 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706721014101])
    ⟨p2,p3,p1706721014101,True.intro⟩ (by decide +kernel)

theorem p10240326084787 : Nat.Prime 10240326084787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,243817287733])
    ⟨p2,p3,p7,p243817287733,True.intro⟩ (by decide +kernel)

theorem p10240326084797 : Nat.Prime 10240326084797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081521199])
    ⟨p2,p2,p2560081521199,True.intro⟩ (by decide +kernel)

theorem p10240326084913 : Nat.Prime 10240326084913 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,7,11,227,12205511])
    ⟨p2,p2,p2,p2,p3,p7,p11,p227,p12205511,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
