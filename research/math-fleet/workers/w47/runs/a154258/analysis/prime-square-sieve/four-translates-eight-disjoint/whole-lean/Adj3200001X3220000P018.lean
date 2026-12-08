import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P010
import Adj3200001X3220000P005
import Adj3200001X3220000P001
import Adj3200001X3220000P002
import Adj3200001X3220000P003
import Adj3200001X3220000P004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p15361 : Nat.Prime 15361 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,3,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,True.intro⟩ (by decide +kernel)

theorem p15373 : Nat.Prime 15373 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,7,61])
    ⟨p2,p2,p3,p3,p7,p61,True.intro⟩ (by decide +kernel)

theorem p15383 : Nat.Prime 15383 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7691])
    ⟨p2,p7691,True.intro⟩ (by decide +kernel)

theorem p15391 : Nat.Prime 15391 :=
  prime_packet (g:=12) (width:=15) (qs:=[2,3,3,3,3,5,19])
    ⟨p2,p3,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p15401 : Nat.Prime 15401 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,5,5,7,11])
    ⟨p2,p2,p2,p5,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p15413 : Nat.Prime 15413 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3853])
    ⟨p2,p2,p3853,True.intro⟩ (by decide +kernel)

theorem p15427 : Nat.Prime 15427 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,857])
    ⟨p2,p3,p3,p857,True.intro⟩ (by decide +kernel)

theorem p15439 : Nat.Prime 15439 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,31,83])
    ⟨p2,p3,p31,p83,True.intro⟩ (by decide +kernel)

theorem p15443 : Nat.Prime 15443 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,1103])
    ⟨p2,p7,p1103,True.intro⟩ (by decide +kernel)

theorem p15451 : Nat.Prime 15451 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,103])
    ⟨p2,p3,p5,p5,p103,True.intro⟩ (by decide +kernel)

theorem p15461 : Nat.Prime 15461 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,773])
    ⟨p2,p2,p5,p773,True.intro⟩ (by decide +kernel)

theorem p15467 : Nat.Prime 15467 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,19,37])
    ⟨p2,p11,p19,p37,True.intro⟩ (by decide +kernel)

theorem p15473 : Nat.Prime 15473 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,967])
    ⟨p2,p2,p2,p2,p967,True.intro⟩ (by decide +kernel)

theorem p15493 : Nat.Prime 15493 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,1291])
    ⟨p2,p2,p3,p1291,True.intro⟩ (by decide +kernel)

theorem p15497 : Nat.Prime 15497 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,13,149])
    ⟨p2,p2,p2,p13,p149,True.intro⟩ (by decide +kernel)

theorem p15511 : Nat.Prime 15511 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,11,47])
    ⟨p2,p3,p5,p11,p47,True.intro⟩ (by decide +kernel)

theorem p15527 : Nat.Prime 15527 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,1109])
    ⟨p2,p7,p1109,True.intro⟩ (by decide +kernel)

theorem p15551 : Nat.Prime 15551 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,5,311])
    ⟨p2,p5,p5,p311,True.intro⟩ (by decide +kernel)

theorem p15559 : Nat.Prime 15559 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2593])
    ⟨p2,p3,p2593,True.intro⟩ (by decide +kernel)

theorem p15569 : Nat.Prime 15569 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,139])
    ⟨p2,p2,p2,p2,p7,p139,True.intro⟩ (by decide +kernel)

theorem p15581 : Nat.Prime 15581 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,19,41])
    ⟨p2,p2,p5,p19,p41,True.intro⟩ (by decide +kernel)

theorem p15583 : Nat.Prime 15583 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,7,53])
    ⟨p2,p3,p7,p7,p53,True.intro⟩ (by decide +kernel)

theorem p15601 : Nat.Prime 15601 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,2,2,2,3,5,5,13])
    ⟨p2,p2,p2,p2,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p15607 : Nat.Prime 15607 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,3,17,17])
    ⟨p2,p3,p3,p3,p17,p17,True.intro⟩ (by decide +kernel)

theorem p15619 : Nat.Prime 15619 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,19,137])
    ⟨p2,p3,p19,p137,True.intro⟩ (by decide +kernel)

theorem p15643 : Nat.Prime 15643 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,11,79])
    ⟨p2,p3,p3,p11,p79,True.intro⟩ (by decide +kernel)

theorem p15647 : Nat.Prime 15647 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7823])
    ⟨p2,p7823,True.intro⟩ (by decide +kernel)

theorem p15649 : Nat.Prime 15649 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,3,163])
    ⟨p2,p2,p2,p2,p2,p3,p163,True.intro⟩ (by decide +kernel)

theorem p15661 : Nat.Prime 15661 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,5,29])
    ⟨p2,p2,p3,p3,p3,p5,p29,True.intro⟩ (by decide +kernel)

theorem p15667 : Nat.Prime 15667 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,373])
    ⟨p2,p3,p7,p373,True.intro⟩ (by decide +kernel)

theorem p15671 : Nat.Prime 15671 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,5,1567])
    ⟨p2,p5,p1567,True.intro⟩ (by decide +kernel)

theorem p15679 : Nat.Prime 15679 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,3,13,67])
    ⟨p2,p3,p3,p13,p67,True.intro⟩ (by decide +kernel)

theorem p15683 : Nat.Prime 15683 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7841])
    ⟨p2,p7841,True.intro⟩ (by decide +kernel)

theorem p15727 : Nat.Prime 15727 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2621])
    ⟨p2,p3,p2621,True.intro⟩ (by decide +kernel)

theorem p15733 : Nat.Prime 15733 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,3,19,23])
    ⟨p2,p2,p3,p3,p19,p23,True.intro⟩ (by decide +kernel)

theorem p15739 : Nat.Prime 15739 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,43,61])
    ⟨p2,p3,p43,p61,True.intro⟩ (by decide +kernel)

theorem p15749 : Nat.Prime 15749 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,31,127])
    ⟨p2,p2,p31,p127,True.intro⟩ (by decide +kernel)

theorem p15761 : Nat.Prime 15761 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,5,197])
    ⟨p2,p2,p2,p2,p5,p197,True.intro⟩ (by decide +kernel)

theorem p15767 : Nat.Prime 15767 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7883])
    ⟨p2,p7883,True.intro⟩ (by decide +kernel)

theorem p15773 : Nat.Prime 15773 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3943])
    ⟨p2,p2,p3943,True.intro⟩ (by decide +kernel)

theorem p15787 : Nat.Prime 15787 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,877])
    ⟨p2,p3,p3,p877,True.intro⟩ (by decide +kernel)

theorem p15791 : Nat.Prime 15791 :=
  prime_packet (g:=29) (width:=15) (qs:=[2,5,1579])
    ⟨p2,p5,p1579,True.intro⟩ (by decide +kernel)

theorem p15803 : Nat.Prime 15803 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7901])
    ⟨p2,p7901,True.intro⟩ (by decide +kernel)

theorem p15809 : Nat.Prime 15809 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,13,19])
    ⟨p2,p2,p2,p2,p2,p2,p13,p19,True.intro⟩ (by decide +kernel)

theorem p15817 : Nat.Prime 15817 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,659])
    ⟨p2,p2,p2,p3,p659,True.intro⟩ (by decide +kernel)

theorem p15859 : Nat.Prime 15859 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,881])
    ⟨p2,p3,p3,p881,True.intro⟩ (by decide +kernel)

theorem p15877 : Nat.Prime 15877 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,3,3,7,7])
    ⟨p2,p2,p3,p3,p3,p3,p7,p7,True.intro⟩ (by decide +kernel)

theorem p15881 : Nat.Prime 15881 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,397])
    ⟨p2,p2,p2,p5,p397,True.intro⟩ (by decide +kernel)

theorem p15887 : Nat.Prime 15887 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,13,47])
    ⟨p2,p13,p13,p47,True.intro⟩ (by decide +kernel)

theorem p15889 : Nat.Prime 15889 :=
  prime_packet (g:=21) (width:=15) (qs:=[2,2,2,2,3,331])
    ⟨p2,p2,p2,p2,p3,p331,True.intro⟩ (by decide +kernel)

theorem p15901 : Nat.Prime 15901 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,5,5,53])
    ⟨p2,p2,p3,p5,p5,p53,True.intro⟩ (by decide +kernel)

theorem p15907 : Nat.Prime 15907 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,11,241])
    ⟨p2,p3,p11,p241,True.intro⟩ (by decide +kernel)

theorem p15913 : Nat.Prime 15913 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,13,17])
    ⟨p2,p2,p2,p3,p3,p13,p17,True.intro⟩ (by decide +kernel)

theorem p15919 : Nat.Prime 15919 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,7,379])
    ⟨p2,p3,p7,p379,True.intro⟩ (by decide +kernel)

theorem p15923 : Nat.Prime 15923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,19,419])
    ⟨p2,p19,p419,True.intro⟩ (by decide +kernel)

theorem p15971 : Nat.Prime 15971 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1597])
    ⟨p2,p5,p1597,True.intro⟩ (by decide +kernel)

theorem p15973 : Nat.Prime 15973 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,3,11,11,11])
    ⟨p2,p2,p3,p11,p11,p11,True.intro⟩ (by decide +kernel)

theorem p15991 : Nat.Prime 15991 :=
  prime_packet (g:=12) (width:=15) (qs:=[2,3,5,13,41])
    ⟨p2,p3,p5,p13,p41,True.intro⟩ (by decide +kernel)

theorem p16001 : Nat.Prime 16001 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,5,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p16007 : Nat.Prime 16007 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,53,151])
    ⟨p2,p53,p151,True.intro⟩ (by decide +kernel)

theorem p16033 : Nat.Prime 16033 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,3,167])
    ⟨p2,p2,p2,p2,p2,p3,p167,True.intro⟩ (by decide +kernel)

theorem p16061 : Nat.Prime 16061 :=
  prime_packet (g:=12) (width:=15) (qs:=[2,2,5,11,73])
    ⟨p2,p2,p5,p11,p73,True.intro⟩ (by decide +kernel)

theorem p16063 : Nat.Prime 16063 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,2677])
    ⟨p2,p3,p2677,True.intro⟩ (by decide +kernel)

theorem p16067 : Nat.Prime 16067 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,29,277])
    ⟨p2,p29,p277,True.intro⟩ (by decide +kernel)

theorem p16069 : Nat.Prime 16069 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,13,103])
    ⟨p2,p2,p3,p13,p103,True.intro⟩ (by decide +kernel)

theorem p16073 : Nat.Prime 16073 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,7,41])
    ⟨p2,p2,p2,p7,p7,p41,True.intro⟩ (by decide +kernel)

theorem p16087 : Nat.Prime 16087 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,383])
    ⟨p2,p3,p7,p383,True.intro⟩ (by decide +kernel)

theorem p16097 : Nat.Prime 16097 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,503])
    ⟨p2,p2,p2,p2,p2,p503,True.intro⟩ (by decide +kernel)

theorem p16103 : Nat.Prime 16103 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,83,97])
    ⟨p2,p83,p97,True.intro⟩ (by decide +kernel)

theorem p16127 : Nat.Prime 16127 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,733])
    ⟨p2,p11,p733,True.intro⟩ (by decide +kernel)

theorem p16139 : Nat.Prime 16139 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,8069])
    ⟨p2,p8069,True.intro⟩ (by decide +kernel)

theorem p16141 : Nat.Prime 16141 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,5,269])
    ⟨p2,p2,p3,p5,p269,True.intro⟩ (by decide +kernel)

theorem p16183 : Nat.Prime 16183 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,29,31])
    ⟨p2,p3,p3,p29,p31,True.intro⟩ (by decide +kernel)

theorem p16187 : Nat.Prime 16187 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,8093])
    ⟨p2,p8093,True.intro⟩ (by decide +kernel)

theorem p16217 : Nat.Prime 16217 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2027])
    ⟨p2,p2,p2,p2027,True.intro⟩ (by decide +kernel)

theorem p16223 : Nat.Prime 16223 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,8111])
    ⟨p2,p8111,True.intro⟩ (by decide +kernel)

theorem p16229 : Nat.Prime 16229 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,4057])
    ⟨p2,p2,p4057,True.intro⟩ (by decide +kernel)

theorem p16231 : Nat.Prime 16231 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,541])
    ⟨p2,p3,p5,p541,True.intro⟩ (by decide +kernel)

theorem p16249 : Nat.Prime 16249 :=
  prime_packet (g:=17) (width:=15) (qs:=[2,2,2,3,677])
    ⟨p2,p2,p2,p3,p677,True.intro⟩ (by decide +kernel)

theorem p16253 : Nat.Prime 16253 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,17,239])
    ⟨p2,p2,p17,p239,True.intro⟩ (by decide +kernel)

theorem p16267 : Nat.Prime 16267 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2711])
    ⟨p2,p3,p2711,True.intro⟩ (by decide +kernel)

theorem p16273 : Nat.Prime 16273 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,3,113])
    ⟨p2,p2,p2,p2,p3,p3,p113,True.intro⟩ (by decide +kernel)

theorem p16301 : Nat.Prime 16301 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,5,163])
    ⟨p2,p2,p5,p5,p163,True.intro⟩ (by decide +kernel)

theorem p16319 : Nat.Prime 16319 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,41,199])
    ⟨p2,p41,p199,True.intro⟩ (by decide +kernel)

theorem p16333 : Nat.Prime 16333 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1361])
    ⟨p2,p2,p3,p1361,True.intro⟩ (by decide +kernel)

theorem p16339 : Nat.Prime 16339 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,389])
    ⟨p2,p3,p7,p389,True.intro⟩ (by decide +kernel)

theorem p16349 : Nat.Prime 16349 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,61,67])
    ⟨p2,p2,p61,p67,True.intro⟩ (by decide +kernel)

theorem p16361 : Nat.Prime 16361 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,409])
    ⟨p2,p2,p2,p5,p409,True.intro⟩ (by decide +kernel)

theorem p16363 : Nat.Prime 16363 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,3,101])
    ⟨p2,p3,p3,p3,p3,p101,True.intro⟩ (by decide +kernel)

theorem p16369 : Nat.Prime 16369 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,11,31])
    ⟨p2,p2,p2,p2,p3,p11,p31,True.intro⟩ (by decide +kernel)

theorem p16411 : Nat.Prime 16411 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,547])
    ⟨p2,p3,p5,p547,True.intro⟩ (by decide +kernel)

theorem p16417 : Nat.Prime 16417 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,2,2,3,3,3,19])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p19,True.intro⟩ (by decide +kernel)

theorem p16421 : Nat.Prime 16421 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,821])
    ⟨p2,p2,p5,p821,True.intro⟩ (by decide +kernel)

theorem p16427 : Nat.Prime 16427 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,43,191])
    ⟨p2,p43,p191,True.intro⟩ (by decide +kernel)

theorem p16447 : Nat.Prime 16447 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,2741])
    ⟨p2,p3,p2741,True.intro⟩ (by decide +kernel)

theorem p16477 : Nat.Prime 16477 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1373])
    ⟨p2,p2,p3,p1373,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000
