import AllSquareTriples
import TripleFullP000
import TripleFullP003
import TripleFullP002
import TripleFullP006
import TripleFullP004
import TripleFullP001
import TripleFullP010
import TripleFullP011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p17033 : Nat.Prime 17033 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2129])
    ⟨p2,p2,p2,p2129,True.intro⟩ (by decide +kernel)

theorem p17041 : Nat.Prime 17041 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,5,71])
    ⟨p2,p2,p2,p2,p3,p5,p71,True.intro⟩ (by decide +kernel)

theorem p17077 : Nat.Prime 17077 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1423])
    ⟨p2,p2,p3,p1423,True.intro⟩ (by decide +kernel)

theorem p17093 : Nat.Prime 17093 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4273])
    ⟨p2,p2,p4273,True.intro⟩ (by decide +kernel)

theorem p17099 : Nat.Prime 17099 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,83,103])
    ⟨p2,p83,p103,True.intro⟩ (by decide +kernel)

theorem p17117 : Nat.Prime 17117 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,11,389])
    ⟨p2,p2,p11,p389,True.intro⟩ (by decide +kernel)

theorem p17123 : Nat.Prime 17123 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1223])
    ⟨p2,p7,p1223,True.intro⟩ (by decide +kernel)

theorem p17137 : Nat.Prime 17137 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,7,17])
    ⟨p2,p2,p2,p2,p3,p3,p7,p17,True.intro⟩ (by decide +kernel)

theorem p17159 : Nat.Prime 17159 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,23,373])
    ⟨p2,p23,p373,True.intro⟩ (by decide +kernel)

theorem p17167 : Nat.Prime 17167 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,2861])
    ⟨p2,p3,p2861,True.intro⟩ (by decide +kernel)

theorem p17189 : Nat.Prime 17189 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4297])
    ⟨p2,p2,p4297,True.intro⟩ (by decide +kernel)

theorem p17191 : Nat.Prime 17191 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,191])
    ⟨p2,p3,p3,p5,p191,True.intro⟩ (by decide +kernel)

theorem p17207 : Nat.Prime 17207 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1229])
    ⟨p2,p7,p1229,True.intro⟩ (by decide +kernel)

theorem p17231 : Nat.Prime 17231 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,1723])
    ⟨p2,p5,p1723,True.intro⟩ (by decide +kernel)

theorem p17239 : Nat.Prime 17239 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,13,13,17])
    ⟨p2,p3,p13,p13,p17,True.intro⟩ (by decide +kernel)

theorem p17257 : Nat.Prime 17257 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,719])
    ⟨p2,p2,p2,p3,p719,True.intro⟩ (by decide +kernel)

theorem p17291 : Nat.Prime 17291 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,7,13,19])
    ⟨p2,p5,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p17293 : Nat.Prime 17293 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,11,131])
    ⟨p2,p2,p3,p11,p131,True.intro⟩ (by decide +kernel)

theorem p17299 : Nat.Prime 17299 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,31,31])
    ⟨p2,p3,p3,p31,p31,True.intro⟩ (by decide +kernel)

theorem p17317 : Nat.Prime 17317 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,13,37])
    ⟨p2,p2,p3,p3,p13,p37,True.intro⟩ (by decide +kernel)

theorem p17351 : Nat.Prime 17351 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,5,347])
    ⟨p2,p5,p5,p347,True.intro⟩ (by decide +kernel)

theorem p17383 : Nat.Prime 17383 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,2897])
    ⟨p2,p3,p2897,True.intro⟩ (by decide +kernel)

theorem p17387 : Nat.Prime 17387 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8693])
    ⟨p2,p8693,True.intro⟩ (by decide +kernel)

theorem p17389 : Nat.Prime 17389 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,3,7,23])
    ⟨p2,p2,p3,p3,p3,p7,p23,True.intro⟩ (by decide +kernel)

theorem p17393 : Nat.Prime 17393 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1087])
    ⟨p2,p2,p2,p2,p1087,True.intro⟩ (by decide +kernel)

theorem p17401 : Nat.Prime 17401 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,5,5,29])
    ⟨p2,p2,p2,p3,p5,p5,p29,True.intro⟩ (by decide +kernel)

theorem p17417 : Nat.Prime 17417 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,311])
    ⟨p2,p2,p2,p7,p311,True.intro⟩ (by decide +kernel)

theorem p17419 : Nat.Prime 17419 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,2903])
    ⟨p2,p3,p2903,True.intro⟩ (by decide +kernel)

theorem p17443 : Nat.Prime 17443 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,17,19])
    ⟨p2,p3,p3,p3,p17,p19,True.intro⟩ (by decide +kernel)

theorem p17449 : Nat.Prime 17449 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,2,2,3,727])
    ⟨p2,p2,p2,p3,p727,True.intro⟩ (by decide +kernel)

theorem p17467 : Nat.Prime 17467 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,41,71])
    ⟨p2,p3,p41,p71,True.intro⟩ (by decide +kernel)

theorem p17471 : Nat.Prime 17471 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,1747])
    ⟨p2,p5,p1747,True.intro⟩ (by decide +kernel)

theorem p17483 : Nat.Prime 17483 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8741])
    ⟨p2,p8741,True.intro⟩ (by decide +kernel)

theorem p17489 : Nat.Prime 17489 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1093])
    ⟨p2,p2,p2,p2,p1093,True.intro⟩ (by decide +kernel)

theorem p17491 : Nat.Prime 17491 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,11,53])
    ⟨p2,p3,p5,p11,p53,True.intro⟩ (by decide +kernel)

theorem p17539 : Nat.Prime 17539 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,37,79])
    ⟨p2,p3,p37,p79,True.intro⟩ (by decide +kernel)

theorem p17551 : Nat.Prime 17551 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,5,5,13])
    ⟨p2,p3,p3,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p17569 : Nat.Prime 17569 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,3,3,61])
    ⟨p2,p2,p2,p2,p2,p3,p3,p61,True.intro⟩ (by decide +kernel)

theorem p17579 : Nat.Prime 17579 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,17,47])
    ⟨p2,p11,p17,p47,True.intro⟩ (by decide +kernel)

theorem p17581 : Nat.Prime 17581 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,3,5,293])
    ⟨p2,p2,p3,p5,p293,True.intro⟩ (by decide +kernel)

theorem p17599 : Nat.Prime 17599 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,7,419])
    ⟨p2,p3,p7,p419,True.intro⟩ (by decide +kernel)

theorem p17623 : Nat.Prime 17623 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,11,89])
    ⟨p2,p3,p3,p11,p89,True.intro⟩ (by decide +kernel)

theorem p17627 : Nat.Prime 17627 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1259])
    ⟨p2,p7,p1259,True.intro⟩ (by decide +kernel)

theorem p17659 : Nat.Prime 17659 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,109])
    ⟨p2,p3,p3,p3,p3,p109,True.intro⟩ (by decide +kernel)

theorem p17681 : Nat.Prime 17681 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,5,13,17])
    ⟨p2,p2,p2,p2,p5,p13,p17,True.intro⟩ (by decide +kernel)

theorem p17683 : Nat.Prime 17683 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,7,421])
    ⟨p2,p3,p7,p421,True.intro⟩ (by decide +kernel)

theorem p17707 : Nat.Prime 17707 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,227])
    ⟨p2,p3,p13,p227,True.intro⟩ (by decide +kernel)

theorem p17713 : Nat.Prime 17713 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,3,3,41])
    ⟨p2,p2,p2,p2,p3,p3,p3,p41,True.intro⟩ (by decide +kernel)

theorem p17729 : Nat.Prime 17729 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,277])
    ⟨p2,p2,p2,p2,p2,p2,p277,True.intro⟩ (by decide +kernel)

theorem p17737 : Nat.Prime 17737 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,739])
    ⟨p2,p2,p2,p3,p739,True.intro⟩ (by decide +kernel)

theorem p17747 : Nat.Prime 17747 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,19,467])
    ⟨p2,p19,p467,True.intro⟩ (by decide +kernel)

theorem p17749 : Nat.Prime 17749 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,17,29])
    ⟨p2,p2,p3,p3,p17,p29,True.intro⟩ (by decide +kernel)

theorem p17761 : Nat.Prime 17761 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,2,2,2,2,3,5,37])
    ⟨p2,p2,p2,p2,p2,p3,p5,p37,True.intro⟩ (by decide +kernel)

theorem p17791 : Nat.Prime 17791 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,593])
    ⟨p2,p3,p5,p593,True.intro⟩ (by decide +kernel)

theorem p17837 : Nat.Prime 17837 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,7,7,13])
    ⟨p2,p2,p7,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p17839 : Nat.Prime 17839 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,991])
    ⟨p2,p3,p3,p991,True.intro⟩ (by decide +kernel)

theorem p17863 : Nat.Prime 17863 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,13,229])
    ⟨p2,p3,p13,p229,True.intro⟩ (by decide +kernel)

theorem p17881 : Nat.Prime 17881 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,5,149])
    ⟨p2,p2,p2,p3,p5,p149,True.intro⟩ (by decide +kernel)

theorem p17891 : Nat.Prime 17891 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,1789])
    ⟨p2,p5,p1789,True.intro⟩ (by decide +kernel)

theorem p17911 : Nat.Prime 17911 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,199])
    ⟨p2,p3,p3,p5,p199,True.intro⟩ (by decide +kernel)

theorem p17923 : Nat.Prime 17923 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,29,103])
    ⟨p2,p3,p29,p103,True.intro⟩ (by decide +kernel)

theorem p17929 : Nat.Prime 17929 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,3,83])
    ⟨p2,p2,p2,p3,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p17939 : Nat.Prime 17939 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8969])
    ⟨p2,p8969,True.intro⟩ (by decide +kernel)

theorem p17957 : Nat.Prime 17957 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,67,67])
    ⟨p2,p2,p67,p67,True.intro⟩ (by decide +kernel)

theorem p17987 : Nat.Prime 17987 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,23,23])
    ⟨p2,p17,p23,p23,True.intro⟩ (by decide +kernel)

theorem p18043 : Nat.Prime 18043 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,31,97])
    ⟨p2,p3,p31,p97,True.intro⟩ (by decide +kernel)

theorem p18049 : Nat.Prime 18049 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,2,2,2,3,47])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p47,True.intro⟩ (by decide +kernel)

theorem p18059 : Nat.Prime 18059 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,9029])
    ⟨p2,p9029,True.intro⟩ (by decide +kernel)

theorem p18061 : Nat.Prime 18061 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,5,7,43])
    ⟨p2,p2,p3,p5,p7,p43,True.intro⟩ (by decide +kernel)

theorem p18077 : Nat.Prime 18077 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,4519])
    ⟨p2,p2,p4519,True.intro⟩ (by decide +kernel)

theorem p18089 : Nat.Prime 18089 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,17,19])
    ⟨p2,p2,p2,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p18097 : Nat.Prime 18097 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,13,29])
    ⟨p2,p2,p2,p2,p3,p13,p29,True.intro⟩ (by decide +kernel)

theorem p18121 : Nat.Prime 18121 :=
  prime_packet (g:=23) (width:=16) (qs:=[2,2,2,3,5,151])
    ⟨p2,p2,p2,p3,p5,p151,True.intro⟩ (by decide +kernel)

theorem p18133 : Nat.Prime 18133 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,1511])
    ⟨p2,p2,p3,p1511,True.intro⟩ (by decide +kernel)

theorem p18149 : Nat.Prime 18149 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,349])
    ⟨p2,p2,p13,p349,True.intro⟩ (by decide +kernel)

theorem p18181 : Nat.Prime 18181 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,5,101])
    ⟨p2,p2,p3,p3,p5,p101,True.intro⟩ (by decide +kernel)

theorem p18191 : Nat.Prime 18191 :=
  prime_packet (g:=29) (width:=16) (qs:=[2,5,17,107])
    ⟨p2,p5,p17,p107,True.intro⟩ (by decide +kernel)

theorem p18199 : Nat.Prime 18199 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,3,3,337])
    ⟨p2,p3,p3,p3,p337,True.intro⟩ (by decide +kernel)

theorem p18211 : Nat.Prime 18211 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,5,607])
    ⟨p2,p3,p5,p607,True.intro⟩ (by decide +kernel)

theorem p18217 : Nat.Prime 18217 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,11,23])
    ⟨p2,p2,p2,p3,p3,p11,p23,True.intro⟩ (by decide +kernel)

theorem p18223 : Nat.Prime 18223 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3037])
    ⟨p2,p3,p3037,True.intro⟩ (by decide +kernel)

theorem p18229 : Nat.Prime 18229 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,31])
    ⟨p2,p2,p3,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p18233 : Nat.Prime 18233 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,43,53])
    ⟨p2,p2,p2,p43,p53,True.intro⟩ (by decide +kernel)

theorem p18251 : Nat.Prime 18251 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,5,5,73])
    ⟨p2,p5,p5,p5,p73,True.intro⟩ (by decide +kernel)

theorem p18253 : Nat.Prime 18253 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,3,13,13])
    ⟨p2,p2,p3,p3,p3,p13,p13,True.intro⟩ (by decide +kernel)

theorem p18257 : Nat.Prime 18257 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,7,163])
    ⟨p2,p2,p2,p2,p7,p163,True.intro⟩ (by decide +kernel)

theorem p18287 : Nat.Prime 18287 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,41,223])
    ⟨p2,p41,p223,True.intro⟩ (by decide +kernel)

theorem p18289 : Nat.Prime 18289 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,3,3,127])
    ⟨p2,p2,p2,p2,p3,p3,p127,True.intro⟩ (by decide +kernel)

theorem p18301 : Nat.Prime 18301 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,5,5,61])
    ⟨p2,p2,p3,p5,p5,p61,True.intro⟩ (by decide +kernel)

theorem p18307 : Nat.Prime 18307 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,3,3,3,113])
    ⟨p2,p3,p3,p3,p3,p113,True.intro⟩ (by decide +kernel)

theorem p18311 : Nat.Prime 18311 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,1831])
    ⟨p2,p5,p1831,True.intro⟩ (by decide +kernel)

theorem p18313 : Nat.Prime 18313 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,7,109])
    ⟨p2,p2,p2,p3,p7,p109,True.intro⟩ (by decide +kernel)

theorem p18329 : Nat.Prime 18329 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,29,79])
    ⟨p2,p2,p2,p29,p79,True.intro⟩ (by decide +kernel)

theorem p18341 : Nat.Prime 18341 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,7,131])
    ⟨p2,p2,p5,p7,p131,True.intro⟩ (by decide +kernel)

theorem p18371 : Nat.Prime 18371 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,11,167])
    ⟨p2,p5,p11,p167,True.intro⟩ (by decide +kernel)

theorem p18379 : Nat.Prime 18379 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1021])
    ⟨p2,p3,p3,p1021,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
