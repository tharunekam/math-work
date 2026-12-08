import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP010
import TripleFullP003
import TripleFullP005
import TripleFullP053
import TripleFullP038
import TripleFullP004
import TripleFullP069
import TripleFullP047
import TripleFullP001
import TripleFullP034
import TripleFullP009
import TripleFullP007
import TripleFullP046
import TripleFullP061
import TripleFullP027
import TripleFullP050
import TripleFullP011
import TripleFullP048
import TripleFullP023
import TripleFullP006
import TripleFullP031
import TripleFullP036
import TripleFullP008
import TripleFullP025
import TripleFullP057
import TripleFullP062
import TripleFullP035
import TripleFullP019
import TripleFullP039
import TripleFullP070
import TripleFullP016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1955831 : Nat.Prime 1955831 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,5,131,1493])
    ⟨p2,p5,p131,p1493,True.intro⟩ (by decide +kernel)

theorem p1960051 : Nat.Prime 1960051 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,5,73,179])
    ⟨p2,p3,p5,p5,p73,p179,True.intro⟩ (by decide +kernel)

theorem p1960201 : Nat.Prime 1960201 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,3,3,3,3,5,5,11,11])
    ⟨p2,p2,p2,p3,p3,p3,p3,p5,p5,p11,p11,True.intro⟩ (by decide +kernel)

theorem p1962953 : Nat.Prime 1962953 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,29,8461])
    ⟨p2,p2,p2,p29,p8461,True.intro⟩ (by decide +kernel)

theorem p1963873 : Nat.Prime 1963873 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,2,2,3,3,3,2273])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p2273,True.intro⟩ (by decide +kernel)

theorem p1965133 : Nat.Prime 1965133 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,3,13,13,17,19])
    ⟨p2,p2,p3,p3,p13,p13,p17,p19,True.intro⟩ (by decide +kernel)

theorem p1967633 : Nat.Prime 1967633 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,31,3967])
    ⟨p2,p2,p2,p2,p31,p3967,True.intro⟩ (by decide +kernel)

theorem p1968137 : Nat.Prime 1968137 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,246017])
    ⟨p2,p2,p2,p246017,True.intro⟩ (by decide +kernel)

theorem p1969609 : Nat.Prime 1969609 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,82067])
    ⟨p2,p2,p2,p3,p82067,True.intro⟩ (by decide +kernel)

theorem p1972259 : Nat.Prime 1972259 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,367,2687])
    ⟨p2,p367,p2687,True.intro⟩ (by decide +kernel)

theorem p1972739 : Nat.Prime 1972739 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,986369])
    ⟨p2,p986369,True.intro⟩ (by decide +kernel)

theorem p1975957 : Nat.Prime 1975957 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,164663])
    ⟨p2,p2,p3,p164663,True.intro⟩ (by decide +kernel)

theorem p1976081 : Nat.Prime 1976081 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,2,2,2,5,17,1453])
    ⟨p2,p2,p2,p2,p5,p17,p1453,True.intro⟩ (by decide +kernel)

theorem p1976201 : Nat.Prime 1976201 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,5,41,241])
    ⟨p2,p2,p2,p5,p5,p41,p241,True.intro⟩ (by decide +kernel)

theorem p1978693 : Nat.Prime 1978693 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,2,3,181,911])
    ⟨p2,p2,p3,p181,p911,True.intro⟩ (by decide +kernel)

theorem p1980263 : Nat.Prime 1980263 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,17,58243])
    ⟨p2,p17,p58243,True.intro⟩ (by decide +kernel)

theorem p1982467 : Nat.Prime 1982467 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,241,457])
    ⟨p2,p3,p3,p241,p457,True.intro⟩ (by decide +kernel)

theorem p1983743 : Nat.Prime 1983743 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,991871])
    ⟨p2,p991871,True.intro⟩ (by decide +kernel)

theorem p1988531 : Nat.Prime 1988531 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,5,29,6857])
    ⟨p2,p5,p29,p6857,True.intro⟩ (by decide +kernel)

theorem p1989059 : Nat.Prime 1989059 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,193,5153])
    ⟨p2,p193,p5153,True.intro⟩ (by decide +kernel)

theorem p1990829 : Nat.Prime 1990829 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,97,733])
    ⟨p2,p2,p7,p97,p733,True.intro⟩ (by decide +kernel)

theorem p1994203 : Nat.Prime 1994203 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,7,7,7,17,19])
    ⟨p2,p3,p3,p7,p7,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p1994567 : Nat.Prime 1994567 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,7,142469])
    ⟨p2,p7,p142469,True.intro⟩ (by decide +kernel)

theorem p1994717 : Nat.Prime 1994717 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,498679])
    ⟨p2,p2,p498679,True.intro⟩ (by decide +kernel)

theorem p1995139 : Nat.Prime 1995139 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,3,36947])
    ⟨p2,p3,p3,p3,p36947,True.intro⟩ (by decide +kernel)

theorem p1997771 : Nat.Prime 1997771 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,199777])
    ⟨p2,p5,p199777,True.intro⟩ (by decide +kernel)

theorem p2002387 : Nat.Prime 2002387 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,61,5471])
    ⟨p2,p3,p61,p5471,True.intro⟩ (by decide +kernel)

theorem p2007001 : Nat.Prime 2007001 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,3,5,5,5,223])
    ⟨p2,p2,p2,p3,p3,p5,p5,p5,p223,True.intro⟩ (by decide +kernel)

theorem p2007149 : Nat.Prime 2007149 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,11,11,11,13,29])
    ⟨p2,p2,p11,p11,p11,p13,p29,True.intro⟩ (by decide +kernel)

theorem p2007617 : Nat.Prime 2007617 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,13,19,127])
    ⟨p2,p2,p2,p2,p2,p2,p13,p19,p127,True.intro⟩ (by decide +kernel)

theorem p2010733 : Nat.Prime 2010733 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,19,8819])
    ⟨p2,p2,p3,p19,p8819,True.intro⟩ (by decide +kernel)

theorem p2011069 : Nat.Prime 2011069 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,3,3,3,2069])
    ⟨p2,p2,p3,p3,p3,p3,p3,p2069,True.intro⟩ (by decide +kernel)

theorem p2014097 : Nat.Prime 2014097 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,7,7,7,367])
    ⟨p2,p2,p2,p2,p7,p7,p7,p367,True.intro⟩ (by decide +kernel)

theorem p2014979 : Nat.Prime 2014979 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,7,29,709])
    ⟨p2,p7,p7,p29,p709,True.intro⟩ (by decide +kernel)

theorem p2019803 : Nat.Prime 2019803 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,1009901])
    ⟨p2,p1009901,True.intro⟩ (by decide +kernel)

theorem p2020313 : Nat.Prime 2020313 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,43,839])
    ⟨p2,p2,p2,p7,p43,p839,True.intro⟩ (by decide +kernel)

theorem p2020321 : Nat.Prime 2020321 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,2,2,2,2,3,3,5,23,61])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p23,p61,True.intro⟩ (by decide +kernel)

theorem p2023201 : Nat.Prime 2023201 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,2,2,2,2,3,3,5,5,281])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p5,p281,True.intro⟩ (by decide +kernel)

theorem p2025251 : Nat.Prime 2025251 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,5,5,5,8101])
    ⟨p2,p5,p5,p5,p8101,True.intro⟩ (by decide +kernel)

theorem p2029991 : Nat.Prime 2029991 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,5,202999])
    ⟨p2,p5,p202999,True.intro⟩ (by decide +kernel)

theorem p2034811 : Nat.Prime 2034811 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,3,3,5,23,983])
    ⟨p2,p3,p3,p5,p23,p983,True.intro⟩ (by decide +kernel)

theorem p2038693 : Nat.Prime 2038693 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,169891])
    ⟨p2,p2,p3,p169891,True.intro⟩ (by decide +kernel)

theorem p2044111 : Nat.Prime 2044111 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,61,1117])
    ⟨p2,p3,p5,p61,p1117,True.intro⟩ (by decide +kernel)

theorem p2046487 : Nat.Prime 2046487 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,13,26237])
    ⟨p2,p3,p13,p26237,True.intro⟩ (by decide +kernel)

theorem p2048063 : Nat.Prime 2048063 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,1024031])
    ⟨p2,p1024031,True.intro⟩ (by decide +kernel)

theorem p2048159 : Nat.Prime 2048159 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,7,146297])
    ⟨p2,p7,p146297,True.intro⟩ (by decide +kernel)

theorem p2049863 : Nat.Prime 2049863 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,1024931])
    ⟨p2,p1024931,True.intro⟩ (by decide +kernel)

theorem p2050889 : Nat.Prime 2050889 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,53,691])
    ⟨p2,p2,p2,p7,p53,p691,True.intro⟩ (by decide +kernel)

theorem p2051111 : Nat.Prime 2051111 :=
  prime_packet (g:=17) (width:=22) (qs:=[2,5,205111])
    ⟨p2,p5,p205111,True.intro⟩ (by decide +kernel)

theorem p2051479 : Nat.Prime 2051479 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,3,11,13,797])
    ⟨p2,p3,p3,p11,p13,p797,True.intro⟩ (by decide +kernel)

theorem p2052907 : Nat.Prime 2052907 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,43,73,109])
    ⟨p2,p3,p43,p73,p109,True.intro⟩ (by decide +kernel)

theorem p2053819 : Nat.Prime 2053819 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,13,67,131])
    ⟨p2,p3,p3,p13,p67,p131,True.intro⟩ (by decide +kernel)

theorem p2057813 : Nat.Prime 2057813 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,514453])
    ⟨p2,p2,p514453,True.intro⟩ (by decide +kernel)

theorem p2058829 : Nat.Prime 2058829 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,37,4637])
    ⟨p2,p2,p3,p37,p4637,True.intro⟩ (by decide +kernel)

theorem p2059573 : Nat.Prime 2059573 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,59,2909])
    ⟨p2,p2,p3,p59,p2909,True.intro⟩ (by decide +kernel)

theorem p2059807 : Nat.Prime 2059807 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,3,7,49043])
    ⟨p2,p3,p7,p49043,True.intro⟩ (by decide +kernel)

theorem p2064187 : Nat.Prime 2064187 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,41,2797])
    ⟨p2,p3,p3,p41,p2797,True.intro⟩ (by decide +kernel)

theorem p2064899 : Nat.Prime 2064899 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,11,47,1997])
    ⟨p2,p11,p47,p1997,True.intro⟩ (by decide +kernel)

theorem p2065489 : Nat.Prime 2065489 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,2,3,37,1163])
    ⟨p2,p2,p2,p2,p3,p37,p1163,True.intro⟩ (by decide +kernel)

theorem p2067511 : Nat.Prime 2067511 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,68917])
    ⟨p2,p3,p5,p68917,True.intro⟩ (by decide +kernel)

theorem p2074217 : Nat.Prime 2074217 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,259277])
    ⟨p2,p2,p2,p259277,True.intro⟩ (by decide +kernel)

theorem p2078651 : Nat.Prime 2078651 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,5,5,7,5939])
    ⟨p2,p5,p5,p7,p5939,True.intro⟩ (by decide +kernel)

theorem p2079149 : Nat.Prime 2079149 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,519787])
    ⟨p2,p2,p519787,True.intro⟩ (by decide +kernel)

theorem p2081047 : Nat.Prime 2081047 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,11,31531])
    ⟨p2,p3,p11,p31531,True.intro⟩ (by decide +kernel)

theorem p2083079 : Nat.Prime 2083079 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,17,197,311])
    ⟨p2,p17,p197,p311,True.intro⟩ (by decide +kernel)

theorem p2083421 : Nat.Prime 2083421 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,73,1427])
    ⟨p2,p2,p5,p73,p1427,True.intro⟩ (by decide +kernel)

theorem p2083643 : Nat.Prime 2083643 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,11,53,1787])
    ⟨p2,p11,p53,p1787,True.intro⟩ (by decide +kernel)

theorem p2085703 : Nat.Prime 2085703 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,3,149,2333])
    ⟨p2,p3,p149,p2333,True.intro⟩ (by decide +kernel)

theorem p2090623 : Nat.Prime 2090623 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,348437])
    ⟨p2,p3,p348437,True.intro⟩ (by decide +kernel)

theorem p2097451 : Nat.Prime 2097451 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,5,5,59,79])
    ⟨p2,p3,p3,p5,p5,p59,p79,True.intro⟩ (by decide +kernel)

theorem p2103449 : Nat.Prime 2103449 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,241,1091])
    ⟨p2,p2,p2,p241,p1091,True.intro⟩ (by decide +kernel)

theorem p2105669 : Nat.Prime 2105669 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,149,3533])
    ⟨p2,p2,p149,p3533,True.intro⟩ (by decide +kernel)

theorem p2107289 : Nat.Prime 2107289 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,263411])
    ⟨p2,p2,p2,p263411,True.intro⟩ (by decide +kernel)

theorem p2113207 : Nat.Prime 2113207 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,3,352201])
    ⟨p2,p3,p352201,True.intro⟩ (by decide +kernel)

theorem p2113733 : Nat.Prime 2113733 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,528433])
    ⟨p2,p2,p528433,True.intro⟩ (by decide +kernel)

theorem p2116693 : Nat.Prime 2116693 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,3,3,47,139])
    ⟨p2,p2,p3,p3,p3,p3,p47,p139,True.intro⟩ (by decide +kernel)

theorem p2119921 : Nat.Prime 2119921 :=
  prime_packet (g:=13) (width:=23) (qs:=[2,2,2,2,3,5,11,11,73])
    ⟨p2,p2,p2,p2,p3,p5,p11,p11,p73,True.intro⟩ (by decide +kernel)

theorem p2120297 : Nat.Prime 2120297 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,265037])
    ⟨p2,p2,p2,p265037,True.intro⟩ (by decide +kernel)

theorem p2121199 : Nat.Prime 2121199 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,3,19,23,809])
    ⟨p2,p3,p19,p23,p809,True.intro⟩ (by decide +kernel)

theorem p2125793 : Nat.Prime 2125793 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,66431])
    ⟨p2,p2,p2,p2,p2,p66431,True.intro⟩ (by decide +kernel)

theorem p2126351 : Nat.Prime 2126351 :=
  prime_packet (g:=13) (width:=23) (qs:=[2,5,5,23,43,43])
    ⟨p2,p5,p5,p23,p43,p43,True.intro⟩ (by decide +kernel)

theorem p2127493 : Nat.Prime 2127493 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,3,19699])
    ⟨p2,p2,p3,p3,p3,p19699,True.intro⟩ (by decide +kernel)

theorem p2130031 : Nat.Prime 2130031 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,3,5,7,7,7,23])
    ⟨p2,p3,p3,p3,p5,p7,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p2134831 : Nat.Prime 2134831 :=
  prime_packet (g:=15) (width:=23) (qs:=[2,3,5,71161])
    ⟨p2,p3,p5,p71161,True.intro⟩ (by decide +kernel)

theorem p2136919 : Nat.Prime 2136919 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,3,7,83,613])
    ⟨p2,p3,p7,p83,p613,True.intro⟩ (by decide +kernel)

theorem p2137391 : Nat.Prime 2137391 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,5,23,9293])
    ⟨p2,p5,p23,p9293,True.intro⟩ (by decide +kernel)

theorem p2138713 : Nat.Prime 2138713 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,3,89113])
    ⟨p2,p2,p2,p3,p89113,True.intro⟩ (by decide +kernel)

theorem p2145067 : Nat.Prime 2145067 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,7,11,4643])
    ⟨p2,p3,p7,p11,p4643,True.intro⟩ (by decide +kernel)

theorem p2147263 : Nat.Prime 2147263 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,13,27529])
    ⟨p2,p3,p13,p27529,True.intro⟩ (by decide +kernel)

theorem p2147461 : Nat.Prime 2147461 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,2,3,5,7,5113])
    ⟨p2,p2,p3,p5,p7,p5113,True.intro⟩ (by decide +kernel)

theorem p2148983 : Nat.Prime 2148983 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,23,31,137])
    ⟨p2,p11,p23,p31,p137,True.intro⟩ (by decide +kernel)

theorem p2149681 : Nat.Prime 2149681 :=
  prime_packet (g:=19) (width:=23) (qs:=[2,2,2,2,3,5,13,13,53])
    ⟨p2,p2,p2,p2,p3,p5,p13,p13,p53,True.intro⟩ (by decide +kernel)

theorem p2150867 : Nat.Prime 2150867 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1075433])
    ⟨p2,p1075433,True.intro⟩ (by decide +kernel)

theorem p2154539 : Nat.Prime 2154539 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,691,1559])
    ⟨p2,p691,p1559,True.intro⟩ (by decide +kernel)

theorem p2157257 : Nat.Prime 2157257 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,41,6577])
    ⟨p2,p2,p2,p41,p6577,True.intro⟩ (by decide +kernel)

theorem p2158259 : Nat.Prime 2158259 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,71,15199])
    ⟨p2,p71,p15199,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
