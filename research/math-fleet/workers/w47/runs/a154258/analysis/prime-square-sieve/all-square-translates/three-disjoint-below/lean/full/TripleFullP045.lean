import AllSquareTriples
import TripleFullP000
import TripleFullP021
import TripleFullP001
import TripleFullP003
import TripleFullP002
import TripleFullP006
import TripleFullP026
import TripleFullP007
import TripleFullP010
import TripleFullP035
import TripleFullP008
import TripleFullP013
import TripleFullP009
import TripleFullP027
import TripleFullP004
import TripleFullP011
import TripleFullP036
import TripleFullP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p132611 : Nat.Prime 132611 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,89,149])
    ⟨p2,p5,p89,p149,True.intro⟩ (by decide +kernel)

theorem p132739 : Nat.Prime 132739 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,22123])
    ⟨p2,p3,p22123,True.intro⟩ (by decide +kernel)

theorem p132751 : Nat.Prime 132751 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,5,5,59])
    ⟨p2,p3,p3,p5,p5,p5,p59,True.intro⟩ (by decide +kernel)

theorem p132833 : Nat.Prime 132833 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,7,593])
    ⟨p2,p2,p2,p2,p2,p7,p593,True.intro⟩ (by decide +kernel)

theorem p133213 : Nat.Prime 133213 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,17,653])
    ⟨p2,p2,p3,p17,p653,True.intro⟩ (by decide +kernel)

theorem p133261 : Nat.Prime 133261 :=
  prime_packet (g:=30) (width:=19) (qs:=[2,2,3,5,2221])
    ⟨p2,p2,p3,p5,p2221,True.intro⟩ (by decide +kernel)

theorem p133321 : Nat.Prime 133321 :=
  prime_packet (g:=28) (width:=19) (qs:=[2,2,2,3,5,11,101])
    ⟨p2,p2,p2,p3,p5,p11,p101,True.intro⟩ (by decide +kernel)

theorem p133337 : Nat.Prime 133337 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,2381])
    ⟨p2,p2,p2,p7,p2381,True.intro⟩ (by decide +kernel)

theorem p133493 : Nat.Prime 133493 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,23,1451])
    ⟨p2,p2,p23,p1451,True.intro⟩ (by decide +kernel)

theorem p133541 : Nat.Prime 133541 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,11,607])
    ⟨p2,p2,p5,p11,p607,True.intro⟩ (by decide +kernel)

theorem p133571 : Nat.Prime 133571 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,19,19,37])
    ⟨p2,p5,p19,p19,p37,True.intro⟩ (by decide +kernel)

theorem p133711 : Nat.Prime 133711 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,4457])
    ⟨p2,p3,p5,p4457,True.intro⟩ (by decide +kernel)

theorem p133843 : Nat.Prime 133843 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,22307])
    ⟨p2,p3,p22307,True.intro⟩ (by decide +kernel)

theorem p133949 : Nat.Prime 133949 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,33487])
    ⟨p2,p2,p33487,True.intro⟩ (by decide +kernel)

theorem p133967 : Nat.Prime 133967 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,7,1367])
    ⟨p2,p7,p7,p1367,True.intro⟩ (by decide +kernel)

theorem p133979 : Nat.Prime 133979 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,5153])
    ⟨p2,p13,p5153,True.intro⟩ (by decide +kernel)

theorem p134059 : Nat.Prime 134059 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,22343])
    ⟨p2,p3,p22343,True.intro⟩ (by decide +kernel)

theorem p134333 : Nat.Prime 134333 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,43,71])
    ⟨p2,p2,p11,p43,p71,True.intro⟩ (by decide +kernel)

theorem p134353 : Nat.Prime 134353 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,2,3,3,3,311])
    ⟨p2,p2,p2,p2,p3,p3,p3,p311,True.intro⟩ (by decide +kernel)

theorem p134369 : Nat.Prime 134369 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,13,17,19])
    ⟨p2,p2,p2,p2,p2,p13,p17,p19,True.intro⟩ (by decide +kernel)

theorem p134609 : Nat.Prime 134609 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,47,179])
    ⟨p2,p2,p2,p2,p47,p179,True.intro⟩ (by decide +kernel)

theorem p134639 : Nat.Prime 134639 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,7,59,163])
    ⟨p2,p7,p59,p163,True.intro⟩ (by decide +kernel)

theorem p134707 : Nat.Prime 134707 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,11,13,157])
    ⟨p2,p3,p11,p13,p157,True.intro⟩ (by decide +kernel)

theorem p134789 : Nat.Prime 134789 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,31,1087])
    ⟨p2,p2,p31,p1087,True.intro⟩ (by decide +kernel)

theorem p135089 : Nat.Prime 135089 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,8443])
    ⟨p2,p2,p2,p2,p8443,True.intro⟩ (by decide +kernel)

theorem p135119 : Nat.Prime 135119 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,67559])
    ⟨p2,p67559,True.intro⟩ (by decide +kernel)

theorem p135173 : Nat.Prime 135173 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,47,719])
    ⟨p2,p2,p47,p719,True.intro⟩ (by decide +kernel)

theorem p135197 : Nat.Prime 135197 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,73,463])
    ⟨p2,p2,p73,p463,True.intro⟩ (by decide +kernel)

theorem p135221 : Nat.Prime 135221 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,6761])
    ⟨p2,p2,p5,p6761,True.intro⟩ (by decide +kernel)

theorem p135349 : Nat.Prime 135349 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,11279])
    ⟨p2,p2,p3,p11279,True.intro⟩ (by decide +kernel)

theorem p135461 : Nat.Prime 135461 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,13,521])
    ⟨p2,p2,p5,p13,p521,True.intro⟩ (by decide +kernel)

theorem p135589 : Nat.Prime 135589 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,11299])
    ⟨p2,p2,p3,p11299,True.intro⟩ (by decide +kernel)

theorem p135607 : Nat.Prime 135607 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,97,233])
    ⟨p2,p3,p97,p233,True.intro⟩ (by decide +kernel)

theorem p135649 : Nat.Prime 135649 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,3,3,157])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p157,True.intro⟩ (by decide +kernel)

theorem p135781 : Nat.Prime 135781 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,5,31,73])
    ⟨p2,p2,p3,p5,p31,p73,True.intro⟩ (by decide +kernel)

theorem p135787 : Nat.Prime 135787 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,7,53,61])
    ⟨p2,p3,p7,p53,p61,True.intro⟩ (by decide +kernel)

theorem p136099 : Nat.Prime 136099 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,7561])
    ⟨p2,p3,p3,p7561,True.intro⟩ (by decide +kernel)

theorem p136193 : Nat.Prime 136193 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,2,2,2,7,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p19,True.intro⟩ (by decide +kernel)

theorem p136319 : Nat.Prime 136319 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,7,7,13,107])
    ⟨p2,p7,p7,p13,p107,True.intro⟩ (by decide +kernel)

theorem p136337 : Nat.Prime 136337 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,8521])
    ⟨p2,p2,p2,p2,p8521,True.intro⟩ (by decide +kernel)

theorem p136483 : Nat.Prime 136483 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,23,23,43])
    ⟨p2,p3,p23,p23,p43,True.intro⟩ (by decide +kernel)

theorem p136621 : Nat.Prime 136621 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,5,11,23])
    ⟨p2,p2,p3,p3,p3,p5,p11,p23,True.intro⟩ (by decide +kernel)

theorem p136651 : Nat.Prime 136651 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5,911])
    ⟨p2,p3,p5,p5,p911,True.intro⟩ (by decide +kernel)

theorem p136769 : Nat.Prime 136769 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2137])
    ⟨p2,p2,p2,p2,p2,p2,p2137,True.intro⟩ (by decide +kernel)

theorem p136813 : Nat.Prime 136813 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,13,877])
    ⟨p2,p2,p3,p13,p877,True.intro⟩ (by decide +kernel)

theorem p136987 : Nat.Prime 136987 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,17,17,79])
    ⟨p2,p3,p17,p17,p79,True.intro⟩ (by decide +kernel)

theorem p137029 : Nat.Prime 137029 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,3,19,601])
    ⟨p2,p2,p3,p19,p601,True.intro⟩ (by decide +kernel)

theorem p137077 : Nat.Prime 137077 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,11423])
    ⟨p2,p2,p3,p11423,True.intro⟩ (by decide +kernel)

theorem p137131 : Nat.Prime 137131 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,7,653])
    ⟨p2,p3,p5,p7,p653,True.intro⟩ (by decide +kernel)

theorem p137147 : Nat.Prime 137147 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,47,1459])
    ⟨p2,p47,p1459,True.intro⟩ (by decide +kernel)

theorem p137201 : Nat.Prime 137201 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,5,7,7,7])
    ⟨p2,p2,p2,p2,p5,p5,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p137239 : Nat.Prime 137239 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,89,257])
    ⟨p2,p3,p89,p257,True.intro⟩ (by decide +kernel)

theorem p137519 : Nat.Prime 137519 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,29,2371])
    ⟨p2,p29,p2371,True.intro⟩ (by decide +kernel)

theorem p137723 : Nat.Prime 137723 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,5297])
    ⟨p2,p13,p5297,True.intro⟩ (by decide +kernel)

theorem p137827 : Nat.Prime 137827 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,3,13,19,31])
    ⟨p2,p3,p3,p13,p19,p31,True.intro⟩ (by decide +kernel)

theorem p138077 : Nat.Prime 138077 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,34519])
    ⟨p2,p2,p34519,True.intro⟩ (by decide +kernel)

theorem p138179 : Nat.Prime 138179 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,59,1171])
    ⟨p2,p59,p1171,True.intro⟩ (by decide +kernel)

theorem p138241 : Nat.Prime 138241 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,3,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p5,True.intro⟩ (by decide +kernel)

theorem p138283 : Nat.Prime 138283 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,19,1213])
    ⟨p2,p3,p19,p1213,True.intro⟩ (by decide +kernel)

theorem p138547 : Nat.Prime 138547 :=
  prime_packet (g:=14) (width:=19) (qs:=[2,3,3,43,179])
    ⟨p2,p3,p3,p43,p179,True.intro⟩ (by decide +kernel)

theorem p138559 : Nat.Prime 138559 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,7,3299])
    ⟨p2,p3,p7,p3299,True.intro⟩ (by decide +kernel)

theorem p138641 : Nat.Prime 138641 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,1733])
    ⟨p2,p2,p2,p2,p5,p1733,True.intro⟩ (by decide +kernel)

theorem p138679 : Nat.Prime 138679 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,29,797])
    ⟨p2,p3,p29,p797,True.intro⟩ (by decide +kernel)

theorem p139067 : Nat.Prime 139067 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,31,2243])
    ⟨p2,p31,p2243,True.intro⟩ (by decide +kernel)

theorem p139091 : Nat.Prime 139091 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,7,1987])
    ⟨p2,p5,p7,p1987,True.intro⟩ (by decide +kernel)

theorem p139177 : Nat.Prime 139177 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,3,1933])
    ⟨p2,p2,p2,p3,p3,p1933,True.intro⟩ (by decide +kernel)

theorem p139241 : Nat.Prime 139241 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,59,59])
    ⟨p2,p2,p2,p5,p59,p59,True.intro⟩ (by decide +kernel)

theorem p139273 : Nat.Prime 139273 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,7,829])
    ⟨p2,p2,p2,p3,p7,p829,True.intro⟩ (by decide +kernel)

theorem p139397 : Nat.Prime 139397 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,34849])
    ⟨p2,p2,p34849,True.intro⟩ (by decide +kernel)

theorem p139493 : Nat.Prime 139493 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,43,811])
    ⟨p2,p2,p43,p811,True.intro⟩ (by decide +kernel)

theorem p139697 : Nat.Prime 139697 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,8731])
    ⟨p2,p2,p2,p2,p8731,True.intro⟩ (by decide +kernel)

theorem p139883 : Nat.Prime 139883 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,69941])
    ⟨p2,p69941,True.intro⟩ (by decide +kernel)

theorem p139907 : Nat.Prime 139907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,5381])
    ⟨p2,p13,p5381,True.intro⟩ (by decide +kernel)

theorem p139967 : Nat.Prime 139967 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,47,1489])
    ⟨p2,p47,p1489,True.intro⟩ (by decide +kernel)

theorem p140053 : Nat.Prime 140053 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,11,1061])
    ⟨p2,p2,p3,p11,p1061,True.intro⟩ (by decide +kernel)

theorem p140111 : Nat.Prime 140111 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,14011])
    ⟨p2,p5,p14011,True.intro⟩ (by decide +kernel)

theorem p140171 : Nat.Prime 140171 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,107,131])
    ⟨p2,p5,p107,p131,True.intro⟩ (by decide +kernel)

theorem p140249 : Nat.Prime 140249 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,47,373])
    ⟨p2,p2,p2,p47,p373,True.intro⟩ (by decide +kernel)

theorem p140263 : Nat.Prime 140263 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,97,241])
    ⟨p2,p3,p97,p241,True.intro⟩ (by decide +kernel)

theorem p140419 : Nat.Prime 140419 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,29,269])
    ⟨p2,p3,p3,p29,p269,True.intro⟩ (by decide +kernel)

theorem p140443 : Nat.Prime 140443 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,89,263])
    ⟨p2,p3,p89,p263,True.intro⟩ (by decide +kernel)

theorem p140533 : Nat.Prime 140533 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,7,7,239])
    ⟨p2,p2,p3,p7,p7,p239,True.intro⟩ (by decide +kernel)

theorem p140729 : Nat.Prime 140729 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,7,359])
    ⟨p2,p2,p2,p7,p7,p359,True.intro⟩ (by decide +kernel)

theorem p140839 : Nat.Prime 140839 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,23473])
    ⟨p2,p3,p23473,True.intro⟩ (by decide +kernel)

theorem p140909 : Nat.Prime 140909 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,35227])
    ⟨p2,p2,p35227,True.intro⟩ (by decide +kernel)

theorem p141067 : Nat.Prime 141067 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,17,461])
    ⟨p2,p3,p3,p17,p461,True.intro⟩ (by decide +kernel)

theorem p141101 : Nat.Prime 141101 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,17,83])
    ⟨p2,p2,p5,p5,p17,p83,True.intro⟩ (by decide +kernel)

theorem p141121 : Nat.Prime 141121 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,2,2,3,3,5,7,7])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,p7,True.intro⟩ (by decide +kernel)

theorem p141263 : Nat.Prime 141263 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,6421])
    ⟨p2,p11,p6421,True.intro⟩ (by decide +kernel)

theorem p141551 : Nat.Prime 141551 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,5,19,149])
    ⟨p2,p5,p5,p19,p149,True.intro⟩ (by decide +kernel)

theorem p141629 : Nat.Prime 141629 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,35407])
    ⟨p2,p2,p35407,True.intro⟩ (by decide +kernel)

theorem p141653 : Nat.Prime 141653 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,5059])
    ⟨p2,p2,p7,p5059,True.intro⟩ (by decide +kernel)

theorem p141773 : Nat.Prime 141773 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,23,23,67])
    ⟨p2,p2,p23,p23,p67,True.intro⟩ (by decide +kernel)

theorem p141803 : Nat.Prime 141803 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,70901])
    ⟨p2,p70901,True.intro⟩ (by decide +kernel)

theorem p141811 : Nat.Prime 141811 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,29,163])
    ⟨p2,p3,p5,p29,p163,True.intro⟩ (by decide +kernel)

theorem p142007 : Nat.Prime 142007 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,19,37,101])
    ⟨p2,p19,p37,p101,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
