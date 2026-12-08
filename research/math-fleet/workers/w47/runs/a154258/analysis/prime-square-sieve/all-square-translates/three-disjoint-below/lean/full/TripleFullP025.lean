import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP016
import TripleFullP006
import TripleFullP004
import TripleFullP001
import TripleFullP005
import TripleFullP003
import TripleFullP009
import TripleFullP007
import TripleFullP010
import TripleFullP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p29851 : Nat.Prime 29851 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,5,199])
    ⟨p2,p3,p5,p5,p199,True.intro⟩ (by decide +kernel)

theorem p29873 : Nat.Prime 29873 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1867])
    ⟨p2,p2,p2,p2,p1867,True.intro⟩ (by decide +kernel)

theorem p29879 : Nat.Prime 29879 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,14939])
    ⟨p2,p14939,True.intro⟩ (by decide +kernel)

theorem p29881 : Nat.Prime 29881 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,5,83])
    ⟨p2,p2,p2,p3,p3,p5,p83,True.intro⟩ (by decide +kernel)

theorem p29921 : Nat.Prime 29921 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,5,11,17])
    ⟨p2,p2,p2,p2,p2,p5,p11,p17,True.intro⟩ (by decide +kernel)

theorem p29947 : Nat.Prime 29947 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,23,31])
    ⟨p2,p3,p7,p23,p31,True.intro⟩ (by decide +kernel)

theorem p29959 : Nat.Prime 29959 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,4993])
    ⟨p2,p3,p4993,True.intro⟩ (by decide +kernel)

theorem p29989 : Nat.Prime 29989 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,7,7,17])
    ⟨p2,p2,p3,p3,p7,p7,p17,True.intro⟩ (by decide +kernel)

theorem p30011 : Nat.Prime 30011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,3001])
    ⟨p2,p5,p3001,True.intro⟩ (by decide +kernel)

theorem p30047 : Nat.Prime 30047 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,83,181])
    ⟨p2,p83,p181,True.intro⟩ (by decide +kernel)

theorem p30091 : Nat.Prime 30091 :=
  prime_packet (g:=21) (width:=16) (qs:=[2,3,5,17,59])
    ⟨p2,p3,p5,p17,p59,True.intro⟩ (by decide +kernel)

theorem p30113 : Nat.Prime 30113 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,941])
    ⟨p2,p2,p2,p2,p2,p941,True.intro⟩ (by decide +kernel)

theorem p30133 : Nat.Prime 30133 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,3,3,3,31])
    ⟨p2,p2,p3,p3,p3,p3,p3,p31,True.intro⟩ (by decide +kernel)

theorem p30137 : Nat.Prime 30137 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3767])
    ⟨p2,p2,p2,p3767,True.intro⟩ (by decide +kernel)

theorem p30139 : Nat.Prime 30139 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5023])
    ⟨p2,p3,p5023,True.intro⟩ (by decide +kernel)

theorem p30181 : Nat.Prime 30181 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,503])
    ⟨p2,p2,p3,p5,p503,True.intro⟩ (by decide +kernel)

theorem p30187 : Nat.Prime 30187 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,3,13,43])
    ⟨p2,p3,p3,p3,p13,p43,True.intro⟩ (by decide +kernel)

theorem p30241 : Nat.Prime 30241 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,3,3,3,5,7])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p30253 : Nat.Prime 30253 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2521])
    ⟨p2,p2,p3,p2521,True.intro⟩ (by decide +kernel)

theorem p30269 : Nat.Prime 30269 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,7,23,47])
    ⟨p2,p2,p7,p23,p47,True.intro⟩ (by decide +kernel)

theorem p30293 : Nat.Prime 30293 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7573])
    ⟨p2,p2,p7573,True.intro⟩ (by decide +kernel)

theorem p30307 : Nat.Prime 30307 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5051])
    ⟨p2,p3,p5051,True.intro⟩ (by decide +kernel)

theorem p30313 : Nat.Prime 30313 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,3,421])
    ⟨p2,p2,p2,p3,p3,p421,True.intro⟩ (by decide +kernel)

theorem p30323 : Nat.Prime 30323 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,15161])
    ⟨p2,p15161,True.intro⟩ (by decide +kernel)

theorem p30341 : Nat.Prime 30341 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,37,41])
    ⟨p2,p2,p5,p37,p41,True.intro⟩ (by decide +kernel)

theorem p30367 : Nat.Prime 30367 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,7,241])
    ⟨p2,p3,p3,p7,p241,True.intro⟩ (by decide +kernel)

theorem p30389 : Nat.Prime 30389 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,71,107])
    ⟨p2,p2,p71,p107,True.intro⟩ (by decide +kernel)

theorem p30391 : Nat.Prime 30391 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,1013])
    ⟨p2,p3,p5,p1013,True.intro⟩ (by decide +kernel)

theorem p30427 : Nat.Prime 30427 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,11,461])
    ⟨p2,p3,p11,p461,True.intro⟩ (by decide +kernel)

theorem p30449 : Nat.Prime 30449 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,11,173])
    ⟨p2,p2,p2,p2,p11,p173,True.intro⟩ (by decide +kernel)

theorem p30469 : Nat.Prime 30469 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2539])
    ⟨p2,p2,p3,p2539,True.intro⟩ (by decide +kernel)

theorem p30509 : Nat.Prime 30509 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,29,263])
    ⟨p2,p2,p29,p263,True.intro⟩ (by decide +kernel)

theorem p30517 : Nat.Prime 30517 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2543])
    ⟨p2,p2,p3,p2543,True.intro⟩ (by decide +kernel)

theorem p30529 : Nat.Prime 30529 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,2,2,3,3,53])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p53,True.intro⟩ (by decide +kernel)

theorem p30539 : Nat.Prime 30539 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,15269])
    ⟨p2,p15269,True.intro⟩ (by decide +kernel)

theorem p30577 : Nat.Prime 30577 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,7,7,13])
    ⟨p2,p2,p2,p2,p3,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p30631 : Nat.Prime 30631 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,1021])
    ⟨p2,p3,p5,p1021,True.intro⟩ (by decide +kernel)

theorem p30637 : Nat.Prime 30637 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,23,37])
    ⟨p2,p2,p3,p3,p23,p37,True.intro⟩ (by decide +kernel)

theorem p30689 : Nat.Prime 30689 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,7,137])
    ⟨p2,p2,p2,p2,p2,p7,p137,True.intro⟩ (by decide +kernel)

theorem p30757 : Nat.Prime 30757 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,11,233])
    ⟨p2,p2,p3,p11,p233,True.intro⟩ (by decide +kernel)

theorem p30773 : Nat.Prime 30773 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,7,7,157])
    ⟨p2,p2,p7,p7,p157,True.intro⟩ (by decide +kernel)

theorem p30781 : Nat.Prime 30781 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,3,3,5,19])
    ⟨p2,p2,p3,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p30817 : Nat.Prime 30817 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,3,3,107])
    ⟨p2,p2,p2,p2,p2,p3,p3,p107,True.intro⟩ (by decide +kernel)

theorem p30853 : Nat.Prime 30853 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,857])
    ⟨p2,p2,p3,p3,p857,True.intro⟩ (by decide +kernel)

theorem p30869 : Nat.Prime 30869 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7717])
    ⟨p2,p2,p7717,True.intro⟩ (by decide +kernel)

theorem p30871 : Nat.Prime 30871 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,7,7,7])
    ⟨p2,p3,p3,p5,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p30881 : Nat.Prime 30881 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,5,193])
    ⟨p2,p2,p2,p2,p2,p5,p193,True.intro⟩ (by decide +kernel)

theorem p30893 : Nat.Prime 30893 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7723])
    ⟨p2,p2,p7723,True.intro⟩ (by decide +kernel)

theorem p30911 : Nat.Prime 30911 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,5,11,281])
    ⟨p2,p5,p11,p281,True.intro⟩ (by decide +kernel)

theorem p30931 : Nat.Prime 30931 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,1031])
    ⟨p2,p3,p5,p1031,True.intro⟩ (by decide +kernel)

theorem p30937 : Nat.Prime 30937 :=
  prime_packet (g:=15) (width:=16) (qs:=[2,2,2,3,1289])
    ⟨p2,p2,p2,p3,p1289,True.intro⟩ (by decide +kernel)

theorem p30941 : Nat.Prime 30941 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,7,13,17])
    ⟨p2,p2,p5,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p30977 : Nat.Prime 30977 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,2,11,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p11,p11,True.intro⟩ (by decide +kernel)

theorem p30983 : Nat.Prime 30983 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,2213])
    ⟨p2,p7,p2213,True.intro⟩ (by decide +kernel)

theorem p31019 : Nat.Prime 31019 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13,1193])
    ⟨p2,p13,p1193,True.intro⟩ (by decide +kernel)

theorem p31033 : Nat.Prime 31033 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,3,431])
    ⟨p2,p2,p2,p3,p3,p431,True.intro⟩ (by decide +kernel)

theorem p31039 : Nat.Prime 31039 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,7,739])
    ⟨p2,p3,p7,p739,True.intro⟩ (by decide +kernel)

theorem p31069 : Nat.Prime 31069 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,863])
    ⟨p2,p2,p3,p3,p863,True.intro⟩ (by decide +kernel)

theorem p31139 : Nat.Prime 31139 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,15569])
    ⟨p2,p15569,True.intro⟩ (by decide +kernel)

theorem p31147 : Nat.Prime 31147 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,29,179])
    ⟨p2,p3,p29,p179,True.intro⟩ (by decide +kernel)

theorem p31153 : Nat.Prime 31153 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,2,3,11,59])
    ⟨p2,p2,p2,p2,p3,p11,p59,True.intro⟩ (by decide +kernel)

theorem p31189 : Nat.Prime 31189 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,3,23,113])
    ⟨p2,p2,p3,p23,p113,True.intro⟩ (by decide +kernel)

theorem p31223 : Nat.Prime 31223 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,67,233])
    ⟨p2,p67,p233,True.intro⟩ (by decide +kernel)

theorem p31237 : Nat.Prime 31237 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,19,137])
    ⟨p2,p2,p3,p19,p137,True.intro⟩ (by decide +kernel)

theorem p31259 : Nat.Prime 31259 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,15629])
    ⟨p2,p15629,True.intro⟩ (by decide +kernel)

theorem p31277 : Nat.Prime 31277 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,1117])
    ⟨p2,p2,p7,p1117,True.intro⟩ (by decide +kernel)

theorem p31319 : Nat.Prime 31319 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,7,2237])
    ⟨p2,p7,p2237,True.intro⟩ (by decide +kernel)

theorem p31321 : Nat.Prime 31321 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,3,5,29])
    ⟨p2,p2,p2,p3,p3,p3,p5,p29,True.intro⟩ (by decide +kernel)

theorem p31333 : Nat.Prime 31333 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,7,373])
    ⟨p2,p2,p3,p7,p373,True.intro⟩ (by decide +kernel)

theorem p31337 : Nat.Prime 31337 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3917])
    ⟨p2,p2,p2,p3917,True.intro⟩ (by decide +kernel)

theorem p31379 : Nat.Prime 31379 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,29,541])
    ⟨p2,p29,p541,True.intro⟩ (by decide +kernel)

theorem p31391 : Nat.Prime 31391 :=
  prime_packet (g:=31) (width:=16) (qs:=[2,5,43,73])
    ⟨p2,p5,p43,p73,True.intro⟩ (by decide +kernel)

theorem p31397 : Nat.Prime 31397 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,47,167])
    ⟨p2,p2,p47,p167,True.intro⟩ (by decide +kernel)

theorem p31477 : Nat.Prime 31477 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,43,61])
    ⟨p2,p2,p3,p43,p61,True.intro⟩ (by decide +kernel)

theorem p31481 : Nat.Prime 31481 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,5,787])
    ⟨p2,p2,p2,p5,p787,True.intro⟩ (by decide +kernel)

theorem p31511 : Nat.Prime 31511 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,23,137])
    ⟨p2,p5,p23,p137,True.intro⟩ (by decide +kernel)

theorem p31531 : Nat.Prime 31531 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,1051])
    ⟨p2,p3,p5,p1051,True.intro⟩ (by decide +kernel)

theorem p31543 : Nat.Prime 31543 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,751])
    ⟨p2,p3,p7,p751,True.intro⟩ (by decide +kernel)

theorem p31567 : Nat.Prime 31567 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5261])
    ⟨p2,p3,p5261,True.intro⟩ (by decide +kernel)

theorem p31573 : Nat.Prime 31573 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,877])
    ⟨p2,p2,p3,p3,p877,True.intro⟩ (by decide +kernel)

theorem p31583 : Nat.Prime 31583 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,15791])
    ⟨p2,p15791,True.intro⟩ (by decide +kernel)

theorem p31643 : Nat.Prime 31643 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13,1217])
    ⟨p2,p13,p1217,True.intro⟩ (by decide +kernel)

theorem p31649 : Nat.Prime 31649 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,23,43])
    ⟨p2,p2,p2,p2,p2,p23,p43,True.intro⟩ (by decide +kernel)

theorem p31663 : Nat.Prime 31663 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1759])
    ⟨p2,p3,p3,p1759,True.intro⟩ (by decide +kernel)

theorem p31687 : Nat.Prime 31687 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5281])
    ⟨p2,p3,p5281,True.intro⟩ (by decide +kernel)

theorem p31727 : Nat.Prime 31727 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,29,547])
    ⟨p2,p29,p547,True.intro⟩ (by decide +kernel)

theorem p31751 : Nat.Prime 31751 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,5,5,127])
    ⟨p2,p5,p5,p5,p127,True.intro⟩ (by decide +kernel)

theorem p31799 : Nat.Prime 31799 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,13,1223])
    ⟨p2,p13,p1223,True.intro⟩ (by decide +kernel)

theorem p31849 : Nat.Prime 31849 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,2,2,3,1327])
    ⟨p2,p2,p2,p3,p1327,True.intro⟩ (by decide +kernel)

theorem p31873 : Nat.Prime 31873 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,2,2,3,83])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p83,True.intro⟩ (by decide +kernel)

theorem p31891 : Nat.Prime 31891 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,1063])
    ⟨p2,p3,p5,p1063,True.intro⟩ (by decide +kernel)

theorem p31973 : Nat.Prime 31973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7993])
    ⟨p2,p2,p7993,True.intro⟩ (by decide +kernel)

theorem p32009 : Nat.Prime 32009 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,4001])
    ⟨p2,p2,p2,p4001,True.intro⟩ (by decide +kernel)

theorem p32027 : Nat.Prime 32027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,67,239])
    ⟨p2,p67,p239,True.intro⟩ (by decide +kernel)

theorem p32051 : Nat.Prime 32051 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,5,5,641])
    ⟨p2,p5,p5,p641,True.intro⟩ (by decide +kernel)

theorem p32059 : Nat.Prime 32059 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,13,137])
    ⟨p2,p3,p3,p13,p137,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
