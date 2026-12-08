import AllSquareTriples
import TripleFullP000
import TripleFullP004
import TripleFullP038
import TripleFullP009
import TripleFullP054
import TripleFullP085
import TripleFullP021
import TripleFullP014
import TripleFullP002
import TripleFullP045
import TripleFullP074
import TripleFullP010
import TripleFullP031
import TripleFullP090
import TripleFullP006
import TripleFullP080
import TripleFullP063
import TripleFullP082
import TripleFullP018
import TripleFullP064
import TripleFullP012
import TripleFullP001
import TripleFullP003
import TripleFullP060
import TripleFullP077
import TripleFullP043
import TripleFullP057
import TripleFullP049
import TripleFullP040
import TripleFullP005
import TripleFullP022
import TripleFullP062
import TripleFullP032
import TripleFullP033
import TripleFullP020
import TripleFullP011
import TripleFullP075
import TripleFullP029
import TripleFullP076
import TripleFullP035
import TripleFullP048
import TripleFullP039
import TripleFullP013
import TripleFullP016
import TripleFullP068
import TripleFullP070
import TripleFullP066
import TripleFullP086
import TripleFullP091
import TripleFullP055
import TripleFullP079

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p25233631 : Nat.Prime 25233631 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,5,37,127,179])
    ⟨p2,p3,p5,p37,p127,p179,True.intro⟩ (by decide +kernel)

theorem p25241273 : Nat.Prime 25241273 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,7,7,19,3389])
    ⟨p2,p2,p2,p7,p7,p19,p3389,True.intro⟩ (by decide +kernel)

theorem p25247069 : Nat.Prime 25247069 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,7,11,81971])
    ⟨p2,p2,p7,p11,p81971,True.intro⟩ (by decide +kernel)

theorem p25332077 : Nat.Prime 25332077 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,7,11,11,7477])
    ⟨p2,p2,p7,p11,p11,p7477,True.intro⟩ (by decide +kernel)

theorem p25456493 : Nat.Prime 25456493 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,23,89,3109])
    ⟨p2,p2,p23,p89,p3109,True.intro⟩ (by decide +kernel)

theorem p25496011 : Nat.Prime 25496011 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,5,283289])
    ⟨p2,p3,p3,p5,p283289,True.intro⟩ (by decide +kernel)

theorem p25577093 : Nat.Prime 25577093 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,6394273])
    ⟨p2,p2,p6394273,True.intro⟩ (by decide +kernel)

theorem p25595309 : Nat.Prime 25595309 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,293,21839])
    ⟨p2,p2,p293,p21839,True.intro⟩ (by decide +kernel)

theorem p25653631 : Nat.Prime 25653631 :=
  prime_packet (g:=15) (width:=26) (qs:=[2,3,5,67,12763])
    ⟨p2,p3,p5,p67,p12763,True.intro⟩ (by decide +kernel)

theorem p25678931 : Nat.Prime 25678931 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,103,107,233])
    ⟨p2,p5,p103,p107,p233,True.intro⟩ (by decide +kernel)

theorem p25702979 : Nat.Prime 25702979 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,7,1303,1409])
    ⟨p2,p7,p1303,p1409,True.intro⟩ (by decide +kernel)

theorem p25791937 : Nat.Prime 25791937 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,2,2,2,3,134333])
    ⟨p2,p2,p2,p2,p2,p2,p3,p134333,True.intro⟩ (by decide +kernel)

theorem p25835729 : Nat.Prime 25835729 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,1614733])
    ⟨p2,p2,p2,p2,p1614733,True.intro⟩ (by decide +kernel)

theorem p25854607 : Nat.Prime 25854607 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,3,47,61,167])
    ⟨p2,p3,p3,p3,p47,p61,p167,True.intro⟩ (by decide +kernel)

theorem p25863191 : Nat.Prime 25863191 :=
  prime_packet (g:=14) (width:=26) (qs:=[2,5,313,8263])
    ⟨p2,p5,p313,p8263,True.intro⟩ (by decide +kernel)

theorem p25867273 : Nat.Prime 25867273 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,3,23,46861])
    ⟨p2,p2,p2,p3,p23,p46861,True.intro⟩ (by decide +kernel)

theorem p25918811 : Nat.Prime 25918811 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,113,22937])
    ⟨p2,p5,p113,p22937,True.intro⟩ (by decide +kernel)

theorem p25921163 : Nat.Prime 25921163 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,12960581])
    ⟨p2,p12960581,True.intro⟩ (by decide +kernel)

theorem p25927751 : Nat.Prime 25927751 :=
  prime_packet (g:=11) (width:=26) (qs:=[2,5,5,5,37,2803])
    ⟨p2,p5,p5,p5,p37,p2803,True.intro⟩ (by decide +kernel)

theorem p26007851 : Nat.Prime 26007851 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,5,11,47287])
    ⟨p2,p5,p5,p11,p47287,True.intro⟩ (by decide +kernel)

theorem p26056517 : Nat.Prime 26056517 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,23,61,4643])
    ⟨p2,p2,p23,p61,p4643,True.intro⟩ (by decide +kernel)

theorem p26064341 : Nat.Prime 26064341 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,53,67,367])
    ⟨p2,p2,p5,p53,p67,p367,True.intro⟩ (by decide +kernel)

theorem p26150249 : Nat.Prime 26150249 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,3268781])
    ⟨p2,p2,p2,p3268781,True.intro⟩ (by decide +kernel)

theorem p26168957 : Nat.Prime 26168957 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,11,594749])
    ⟨p2,p2,p11,p594749,True.intro⟩ (by decide +kernel)

theorem p26176391 : Nat.Prime 26176391 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,5,37,263,269])
    ⟨p2,p5,p37,p263,p269,True.intro⟩ (by decide +kernel)

theorem p26179603 : Nat.Prime 26179603 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,4363267])
    ⟨p2,p3,p4363267,True.intro⟩ (by decide +kernel)

theorem p26200501 : Nat.Prime 26200501 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,3,5,5,5,17467])
    ⟨p2,p2,p3,p5,p5,p5,p17467,True.intro⟩ (by decide +kernel)

theorem p26223643 : Nat.Prime 26223643 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,3,3,181,2683])
    ⟨p2,p3,p3,p3,p181,p2683,True.intro⟩ (by decide +kernel)

theorem p26230639 : Nat.Prime 26230639 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,7,624539])
    ⟨p2,p3,p7,p624539,True.intro⟩ (by decide +kernel)

theorem p26242453 : Nat.Prime 26242453 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,3,71,10267])
    ⟨p2,p2,p3,p3,p71,p10267,True.intro⟩ (by decide +kernel)

theorem p26257739 : Nat.Prime 26257739 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,13,523,1931])
    ⟨p2,p13,p523,p1931,True.intro⟩ (by decide +kernel)

theorem p26270941 : Nat.Prime 26270941 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,2,3,5,437849])
    ⟨p2,p2,p3,p5,p437849,True.intro⟩ (by decide +kernel)

theorem p26271877 : Nat.Prime 26271877 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,3,2189323])
    ⟨p2,p2,p3,p2189323,True.intro⟩ (by decide +kernel)

theorem p26304409 : Nat.Prime 26304409 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,3,3,13,157,179])
    ⟨p2,p2,p2,p3,p3,p13,p157,p179,True.intro⟩ (by decide +kernel)

theorem p26326933 : Nat.Prime 26326933 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,19,115469])
    ⟨p2,p2,p3,p19,p115469,True.intro⟩ (by decide +kernel)

theorem p26335657 : Nat.Prime 26335657 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,3,3,365773])
    ⟨p2,p2,p2,p3,p3,p365773,True.intro⟩ (by decide +kernel)

theorem p26343511 : Nat.Prime 26343511 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,3,5,23,73,523])
    ⟨p2,p3,p5,p23,p73,p523,True.intro⟩ (by decide +kernel)

theorem p26358751 : Nat.Prime 26358751 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,3,5,5,5,5,11,71])
    ⟨p2,p3,p3,p3,p5,p5,p5,p5,p11,p71,True.intro⟩ (by decide +kernel)

theorem p26389873 : Nat.Prime 26389873 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,2,3,3,183263])
    ⟨p2,p2,p2,p2,p3,p3,p183263,True.intro⟩ (by decide +kernel)

theorem p26565829 : Nat.Prime 26565829 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,23,101,953])
    ⟨p2,p2,p3,p23,p101,p953,True.intro⟩ (by decide +kernel)

theorem p26607457 : Nat.Prime 26607457 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,2,2,3,3,92387])
    ⟨p2,p2,p2,p2,p2,p3,p3,p92387,True.intro⟩ (by decide +kernel)

theorem p26639567 : Nat.Prime 26639567 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,23,761,761])
    ⟨p2,p23,p761,p761,True.intro⟩ (by decide +kernel)

theorem p26707099 : Nat.Prime 26707099 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,11,113,3581])
    ⟨p2,p3,p11,p113,p3581,True.intro⟩ (by decide +kernel)

theorem p26741191 : Nat.Prime 26741191 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,5,7,29,4391])
    ⟨p2,p3,p5,p7,p29,p4391,True.intro⟩ (by decide +kernel)

theorem p26792707 : Nat.Prime 26792707 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,181,24671])
    ⟨p2,p3,p181,p24671,True.intro⟩ (by decide +kernel)

theorem p26876221 : Nat.Prime 26876221 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,5,7,89,719])
    ⟨p2,p2,p3,p5,p7,p89,p719,True.intro⟩ (by decide +kernel)

theorem p26910673 : Nat.Prime 26910673 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,2,3,560639])
    ⟨p2,p2,p2,p2,p3,p560639,True.intro⟩ (by decide +kernel)

theorem p27046171 : Nat.Prime 27046171 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,3,5,109,919])
    ⟨p2,p3,p3,p3,p5,p109,p919,True.intro⟩ (by decide +kernel)

theorem p27117833 : Nat.Prime 27117833 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,7,683,709])
    ⟨p2,p2,p2,p7,p683,p709,True.intro⟩ (by decide +kernel)

theorem p27122999 : Nat.Prime 27122999 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,7,37,52361])
    ⟨p2,p7,p37,p52361,True.intro⟩ (by decide +kernel)

theorem p27131029 : Nat.Prime 27131029 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,3,2260919])
    ⟨p2,p2,p3,p2260919,True.intro⟩ (by decide +kernel)

theorem p27230881 : Nat.Prime 27230881 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,2,2,3,5,56731])
    ⟨p2,p2,p2,p2,p2,p3,p5,p56731,True.intro⟩ (by decide +kernel)

theorem p27253463 : Nat.Prime 27253463 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,13626731])
    ⟨p2,p13626731,True.intro⟩ (by decide +kernel)

theorem p27273553 : Nat.Prime 27273553 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,2,3,31,18329])
    ⟨p2,p2,p2,p2,p3,p31,p18329,True.intro⟩ (by decide +kernel)

theorem p27291941 : Nat.Prime 27291941 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,13,37,2837])
    ⟨p2,p2,p5,p13,p37,p2837,True.intro⟩ (by decide +kernel)

theorem p27303053 : Nat.Prime 27303053 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,7,47,20747])
    ⟨p2,p2,p7,p47,p20747,True.intro⟩ (by decide +kernel)

theorem p27308977 : Nat.Prime 27308977 :=
  prime_packet (g:=10) (width:=26) (qs:=[2,2,2,2,3,59,9643])
    ⟨p2,p2,p2,p2,p3,p59,p9643,True.intro⟩ (by decide +kernel)

theorem p27353999 : Nat.Prime 27353999 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,7,1953857])
    ⟨p2,p7,p1953857,True.intro⟩ (by decide +kernel)

theorem p27380747 : Nat.Prime 27380747 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,13690373])
    ⟨p2,p13690373,True.intro⟩ (by decide +kernel)

theorem p27395387 : Nat.Prime 27395387 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,43,461,691])
    ⟨p2,p43,p461,p691,True.intro⟩ (by decide +kernel)

theorem p27430217 : Nat.Prime 27430217 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,11,11,43,659])
    ⟨p2,p2,p2,p11,p11,p43,p659,True.intro⟩ (by decide +kernel)

theorem p27511207 : Nat.Prime 27511207 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,3,113,40577])
    ⟨p2,p3,p113,p40577,True.intro⟩ (by decide +kernel)

theorem p27546419 : Nat.Prime 27546419 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,47,131,2237])
    ⟨p2,p47,p131,p2237,True.intro⟩ (by decide +kernel)

theorem p27553919 : Nat.Prime 27553919 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,7,1968137])
    ⟨p2,p7,p1968137,True.intro⟩ (by decide +kernel)

theorem p27556511 : Nat.Prime 27556511 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,5,41,67211])
    ⟨p2,p5,p41,p67211,True.intro⟩ (by decide +kernel)

theorem p27575621 : Nat.Prime 27575621 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,23,151,397])
    ⟨p2,p2,p5,p23,p151,p397,True.intro⟩ (by decide +kernel)

theorem p27655157 : Nat.Prime 27655157 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,41,168629])
    ⟨p2,p2,p41,p168629,True.intro⟩ (by decide +kernel)

theorem p27695189 : Nat.Prime 27695189 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,79,87643])
    ⟨p2,p2,p79,p87643,True.intro⟩ (by decide +kernel)

theorem p27772403 : Nat.Prime 27772403 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,7,1983743])
    ⟨p2,p7,p1983743,True.intro⟩ (by decide +kernel)

theorem p27791249 : Nat.Prime 27791249 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,151,11503])
    ⟨p2,p2,p2,p2,p151,p11503,True.intro⟩ (by decide +kernel)

theorem p27877669 : Nat.Prime 27877669 :=
  prime_packet (g:=10) (width:=26) (qs:=[2,2,3,7,7,7,13,521])
    ⟨p2,p2,p3,p7,p7,p7,p13,p521,True.intro⟩ (by decide +kernel)

theorem p28096073 : Nat.Prime 28096073 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,233,15073])
    ⟨p2,p2,p2,p233,p15073,True.intro⟩ (by decide +kernel)

theorem p28160903 : Nat.Prime 28160903 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,7,11,107,1709])
    ⟨p2,p7,p11,p107,p1709,True.intro⟩ (by decide +kernel)

theorem p28161779 : Nat.Prime 28161779 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,223,233,271])
    ⟨p2,p223,p233,p271,True.intro⟩ (by decide +kernel)

theorem p28204711 : Nat.Prime 28204711 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,3,5,940157])
    ⟨p2,p3,p5,p940157,True.intro⟩ (by decide +kernel)

theorem p28254601 : Nat.Prime 28254601 :=
  prime_packet (g:=17) (width:=26) (qs:=[2,2,2,3,3,5,5,11,1427])
    ⟨p2,p2,p2,p3,p3,p5,p5,p11,p1427,True.intro⟩ (by decide +kernel)

theorem p28334849 : Nat.Prime 28334849 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,2,2,2,2,151,733])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p151,p733,True.intro⟩ (by decide +kernel)

theorem p28348643 : Nat.Prime 28348643 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,7,257,7879])
    ⟨p2,p7,p257,p7879,True.intro⟩ (by decide +kernel)

theorem p28354379 : Nat.Prime 28354379 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,13,1090553])
    ⟨p2,p13,p1090553,True.intro⟩ (by decide +kernel)

theorem p28513781 : Nat.Prime 28513781 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,197,7237])
    ⟨p2,p2,p5,p197,p7237,True.intro⟩ (by decide +kernel)

theorem p28545563 : Nat.Prime 28545563 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,19,751199])
    ⟨p2,p19,p751199,True.intro⟩ (by decide +kernel)

theorem p28588709 : Nat.Prime 28588709 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,499,14323])
    ⟨p2,p2,p499,p14323,True.intro⟩ (by decide +kernel)

theorem p28620149 : Nat.Prime 28620149 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,7155037])
    ⟨p2,p2,p7155037,True.intro⟩ (by decide +kernel)

theorem p28697341 : Nat.Prime 28697341 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,3,5,7,7,43,227])
    ⟨p2,p2,p3,p5,p7,p7,p43,p227,True.intro⟩ (by decide +kernel)

theorem p28708513 : Nat.Prime 28708513 :=
  prime_packet (g:=15) (width:=26) (qs:=[2,2,2,2,2,3,7,7,17,359])
    ⟨p2,p2,p2,p2,p2,p3,p7,p7,p17,p359,True.intro⟩ (by decide +kernel)

theorem p28976371 : Nat.Prime 28976371 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,5,283,3413])
    ⟨p2,p3,p5,p283,p3413,True.intro⟩ (by decide +kernel)

theorem p29040241 : Nat.Prime 29040241 :=
  prime_packet (g:=11) (width:=26) (qs:=[2,2,2,2,3,5,121001])
    ⟨p2,p2,p2,p2,p3,p5,p121001,True.intro⟩ (by decide +kernel)

theorem p29066627 : Nat.Prime 29066627 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,14533313])
    ⟨p2,p14533313,True.intro⟩ (by decide +kernel)

theorem p29069927 : Nat.Prime 29069927 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,1321,11003])
    ⟨p2,p1321,p11003,True.intro⟩ (by decide +kernel)

theorem p29171893 : Nat.Prime 29171893 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,2430991])
    ⟨p2,p2,p3,p2430991,True.intro⟩ (by decide +kernel)

theorem p29190433 : Nat.Prime 29190433 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,2,2,3,304067])
    ⟨p2,p2,p2,p2,p2,p3,p304067,True.intro⟩ (by decide +kernel)

theorem p29264761 : Nat.Prime 29264761 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,2,2,3,3,3,5,7,7,7,79])
    ⟨p2,p2,p2,p3,p3,p3,p5,p7,p7,p7,p79,True.intro⟩ (by decide +kernel)

theorem p29266331 : Nat.Prime 29266331 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,2926633])
    ⟨p2,p5,p2926633,True.intro⟩ (by decide +kernel)

theorem p29339341 : Nat.Prime 29339341 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,5,241,2029])
    ⟨p2,p2,p3,p5,p241,p2029,True.intro⟩ (by decide +kernel)

theorem p29346851 : Nat.Prime 29346851 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,5,13,13,23,151])
    ⟨p2,p5,p5,p13,p13,p23,p151,True.intro⟩ (by decide +kernel)

theorem p29371877 : Nat.Prime 29371877 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,1997,3677])
    ⟨p2,p2,p1997,p3677,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
