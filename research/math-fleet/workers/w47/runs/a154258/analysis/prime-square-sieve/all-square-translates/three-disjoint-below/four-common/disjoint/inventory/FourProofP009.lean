import FourSetWitness
import FourProofP000
import FourProofP007
import FourProofP004
import FourProofP003
import FourProofP008
import FourProofP006
import FourProofP005
import FourProofP002
import FourProofP001

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p60521 : Nat.Prime 60521 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,17,89])
    ⟨p2,p2,p2,p5,p17,p89,True.intro⟩ (by decide +kernel)

theorem p61091 : Nat.Prime 61091 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,41,149])
    ⟨p2,p5,p41,p149,True.intro⟩ (by decide +kernel)

theorem p61967 : Nat.Prime 61967 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,30983])
    ⟨p2,p30983,True.intro⟩ (by decide +kernel)

theorem p61991 : Nat.Prime 61991 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,5,6199])
    ⟨p2,p5,p6199,True.intro⟩ (by decide +kernel)

theorem p62171 : Nat.Prime 62171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,6217])
    ⟨p2,p5,p6217,True.intro⟩ (by decide +kernel)

theorem p62189 : Nat.Prime 62189 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,2221])
    ⟨p2,p2,p7,p2221,True.intro⟩ (by decide +kernel)

theorem p62401 : Nat.Prime 62401 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,2,2,3,5,5,13])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p62987 : Nat.Prime 62987 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,11,409])
    ⟨p2,p7,p11,p409,True.intro⟩ (by decide +kernel)

theorem p63277 : Nat.Prime 63277 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5273])
    ⟨p2,p2,p3,p5273,True.intro⟩ (by decide +kernel)

theorem p63743 : Nat.Prime 63743 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,29,157])
    ⟨p2,p7,p29,p157,True.intro⟩ (by decide +kernel)

theorem p64439 : Nat.Prime 64439 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,11,29,101])
    ⟨p2,p11,p29,p101,True.intro⟩ (by decide +kernel)

theorem p65393 : Nat.Prime 65393 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,61,67])
    ⟨p2,p2,p2,p2,p61,p67,True.intro⟩ (by decide +kernel)

theorem p65609 : Nat.Prime 65609 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,59,139])
    ⟨p2,p2,p2,p59,p139,True.intro⟩ (by decide +kernel)

theorem p65633 : Nat.Prime 65633 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,7,293])
    ⟨p2,p2,p2,p2,p2,p7,p293,True.intro⟩ (by decide +kernel)

theorem p66047 : Nat.Prime 66047 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,33023])
    ⟨p2,p33023,True.intro⟩ (by decide +kernel)

theorem p66301 : Nat.Prime 66301 :=
  prime_packet (g:=22) (width:=18) (qs:=[2,2,3,5,5,13,17])
    ⟨p2,p2,p3,p5,p5,p13,p17,True.intro⟩ (by decide +kernel)

theorem p66721 : Nat.Prime 66721 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,3,5,139])
    ⟨p2,p2,p2,p2,p2,p3,p5,p139,True.intro⟩ (by decide +kernel)

theorem p67049 : Nat.Prime 67049 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,17,17,29])
    ⟨p2,p2,p2,p17,p17,p29,True.intro⟩ (by decide +kernel)

theorem p67589 : Nat.Prime 67589 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,61,277])
    ⟨p2,p2,p61,p277,True.intro⟩ (by decide +kernel)

theorem p68311 : Nat.Prime 68311 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,3,5,11,23])
    ⟨p2,p3,p3,p3,p5,p11,p23,True.intro⟩ (by decide +kernel)

theorem p68581 : Nat.Prime 68581 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,3,5,127])
    ⟨p2,p2,p3,p3,p3,p5,p127,True.intro⟩ (by decide +kernel)

theorem p69163 : Nat.Prime 69163 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11527])
    ⟨p2,p3,p11527,True.intro⟩ (by decide +kernel)

theorem p69193 : Nat.Prime 69193 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,3,31,31])
    ⟨p2,p2,p2,p3,p3,p31,p31,True.intro⟩ (by decide +kernel)

theorem p69767 : Nat.Prime 69767 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,34883])
    ⟨p2,p34883,True.intro⟩ (by decide +kernel)

theorem p69929 : Nat.Prime 69929 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,8741])
    ⟨p2,p2,p2,p8741,True.intro⟩ (by decide +kernel)

theorem p71471 : Nat.Prime 71471 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,1021])
    ⟨p2,p5,p7,p1021,True.intro⟩ (by decide +kernel)

theorem p71503 : Nat.Prime 71503 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,17,701])
    ⟨p2,p3,p17,p701,True.intro⟩ (by decide +kernel)

theorem p72047 : Nat.Prime 72047 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,13,17,163])
    ⟨p2,p13,p17,p163,True.intro⟩ (by decide +kernel)

theorem p72271 : Nat.Prime 72271 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5,11,73])
    ⟨p2,p3,p3,p5,p11,p73,True.intro⟩ (by decide +kernel)

theorem p72353 : Nat.Prime 72353 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,7,17,19])
    ⟨p2,p2,p2,p2,p2,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p73259 : Nat.Prime 73259 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,36629])
    ⟨p2,p36629,True.intro⟩ (by decide +kernel)

theorem p73433 : Nat.Prime 73433 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,67,137])
    ⟨p2,p2,p2,p67,p137,True.intro⟩ (by decide +kernel)

theorem p74381 : Nat.Prime 74381 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,3719])
    ⟨p2,p2,p5,p3719,True.intro⟩ (by decide +kernel)

theorem p75079 : Nat.Prime 75079 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,43,97])
    ⟨p2,p3,p3,p43,p97,True.intro⟩ (by decide +kernel)

theorem p75539 : Nat.Prime 75539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,179,211])
    ⟨p2,p179,p211,True.intro⟩ (by decide +kernel)

theorem p76303 : Nat.Prime 76303 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,3,157])
    ⟨p2,p3,p3,p3,p3,p3,p157,True.intro⟩ (by decide +kernel)

theorem p76697 : Nat.Prime 76697 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,9587])
    ⟨p2,p2,p2,p9587,True.intro⟩ (by decide +kernel)

theorem p77249 : Nat.Prime 77249 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,17,71])
    ⟨p2,p2,p2,p2,p2,p2,p17,p71,True.intro⟩ (by decide +kernel)

theorem p77323 : Nat.Prime 77323 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,7,263])
    ⟨p2,p3,p7,p7,p263,True.intro⟩ (by decide +kernel)

theorem p77747 : Nat.Prime 77747 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,38873])
    ⟨p2,p38873,True.intro⟩ (by decide +kernel)

theorem p78259 : Nat.Prime 78259 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13043])
    ⟨p2,p3,p13043,True.intro⟩ (by decide +kernel)

theorem p78929 : Nat.Prime 78929 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,4933])
    ⟨p2,p2,p2,p2,p4933,True.intro⟩ (by decide +kernel)

theorem p79939 : Nat.Prime 79939 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4441])
    ⟨p2,p3,p3,p4441,True.intro⟩ (by decide +kernel)

theorem p80341 : Nat.Prime 80341 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5,13,103])
    ⟨p2,p2,p3,p5,p13,p103,True.intro⟩ (by decide +kernel)

theorem p80369 : Nat.Prime 80369 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5023])
    ⟨p2,p2,p2,p2,p5023,True.intro⟩ (by decide +kernel)

theorem p80527 : Nat.Prime 80527 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13421])
    ⟨p2,p3,p13421,True.intro⟩ (by decide +kernel)

theorem p80929 : Nat.Prime 80929 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,2,2,3,3,281])
    ⟨p2,p2,p2,p2,p2,p3,p3,p281,True.intro⟩ (by decide +kernel)

theorem p82153 : Nat.Prime 82153 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,7,163])
    ⟨p2,p2,p2,p3,p3,p7,p163,True.intro⟩ (by decide +kernel)

theorem p82471 : Nat.Prime 82471 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,2749])
    ⟨p2,p3,p5,p2749,True.intro⟩ (by decide +kernel)

theorem p82721 : Nat.Prime 82721 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,2,5,11,47])
    ⟨p2,p2,p2,p2,p2,p5,p11,p47,True.intro⟩ (by decide +kernel)

theorem p82763 : Nat.Prime 82763 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,41381])
    ⟨p2,p41381,True.intro⟩ (by decide +kernel)

theorem p85847 : Nat.Prime 85847 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,42923])
    ⟨p2,p42923,True.intro⟩ (by decide +kernel)

theorem p85991 : Nat.Prime 85991 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,5,8599])
    ⟨p2,p5,p8599,True.intro⟩ (by decide +kernel)

theorem p86423 : Nat.Prime 86423 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,6173])
    ⟨p2,p7,p6173,True.intro⟩ (by decide +kernel)

theorem p86453 : Nat.Prime 86453 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,21613])
    ⟨p2,p2,p21613,True.intro⟩ (by decide +kernel)

theorem p86851 : Nat.Prime 86851 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,5,193])
    ⟨p2,p3,p3,p5,p5,p193,True.intro⟩ (by decide +kernel)

theorem p87281 : Nat.Prime 87281 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,1091])
    ⟨p2,p2,p2,p2,p5,p1091,True.intro⟩ (by decide +kernel)

theorem p87539 : Nat.Prime 87539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,23,173])
    ⟨p2,p11,p23,p173,True.intro⟩ (by decide +kernel)

theorem p87743 : Nat.Prime 87743 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,19,2309])
    ⟨p2,p19,p2309,True.intro⟩ (by decide +kernel)

theorem p89603 : Nat.Prime 89603 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,71,631])
    ⟨p2,p71,p631,True.intro⟩ (by decide +kernel)

theorem p90947 : Nat.Prime 90947 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,37,1229])
    ⟨p2,p37,p1229,True.intro⟩ (by decide +kernel)

theorem p91459 : Nat.Prime 91459 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5081])
    ⟨p2,p3,p3,p5081,True.intro⟩ (by decide +kernel)

theorem p91997 : Nat.Prime 91997 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,109,211])
    ⟨p2,p2,p109,p211,True.intro⟩ (by decide +kernel)

theorem p92119 : Nat.Prime 92119 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13,1181])
    ⟨p2,p3,p13,p1181,True.intro⟩ (by decide +kernel)

theorem p92767 : Nat.Prime 92767 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,15461])
    ⟨p2,p3,p15461,True.intro⟩ (by decide +kernel)

theorem p94099 : Nat.Prime 94099 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,15683])
    ⟨p2,p3,p15683,True.intro⟩ (by decide +kernel)

theorem p94379 : Nat.Prime 94379 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,47189])
    ⟨p2,p47189,True.intro⟩ (by decide +kernel)

theorem p95791 : Nat.Prime 95791 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,31,103])
    ⟨p2,p3,p5,p31,p103,True.intro⟩ (by decide +kernel)

theorem p96461 : Nat.Prime 96461 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,7,13,53])
    ⟨p2,p2,p5,p7,p13,p53,True.intro⟩ (by decide +kernel)

theorem p96697 : Nat.Prime 96697 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,3,17,79])
    ⟨p2,p2,p2,p3,p3,p17,p79,True.intro⟩ (by decide +kernel)

theorem p97829 : Nat.Prime 97829 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,37,661])
    ⟨p2,p2,p37,p661,True.intro⟩ (by decide +kernel)

theorem p97967 : Nat.Prime 97967 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,61,73])
    ⟨p2,p11,p61,p73,True.intro⟩ (by decide +kernel)

theorem p98123 : Nat.Prime 98123 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,71,691])
    ⟨p2,p71,p691,True.intro⟩ (by decide +kernel)

theorem p99259 : Nat.Prime 99259 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,71,233])
    ⟨p2,p3,p71,p233,True.intro⟩ (by decide +kernel)

theorem p99623 : Nat.Prime 99623 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,49811])
    ⟨p2,p49811,True.intro⟩ (by decide +kernel)

theorem p100483 : Nat.Prime 100483 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,16747])
    ⟨p2,p3,p16747,True.intro⟩ (by decide +kernel)

theorem p100787 : Nat.Prime 100787 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,23,313])
    ⟨p2,p7,p23,p313,True.intro⟩ (by decide +kernel)

theorem p100799 : Nat.Prime 100799 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,101,499])
    ⟨p2,p101,p499,True.intro⟩ (by decide +kernel)

theorem p102877 : Nat.Prime 102877 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,8573])
    ⟨p2,p2,p3,p8573,True.intro⟩ (by decide +kernel)

theorem p109547 : Nat.Prime 109547 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,54773])
    ⟨p2,p54773,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
