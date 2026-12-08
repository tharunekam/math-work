import AllSquareTriples
import TripleFullP000
import TripleFullP013
import TripleFullP007
import TripleFullP001
import TripleFullP004
import TripleFullP005
import TripleFullP003
import TripleFullP002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p21713 : Nat.Prime 21713 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,23,59])
    ⟨p2,p2,p2,p2,p23,p59,True.intro⟩ (by decide +kernel)

theorem p21727 : Nat.Prime 21727 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,17,71])
    ⟨p2,p3,p3,p17,p71,True.intro⟩ (by decide +kernel)

theorem p21757 : Nat.Prime 21757 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,7,7,37])
    ⟨p2,p2,p3,p7,p7,p37,True.intro⟩ (by decide +kernel)

theorem p21767 : Nat.Prime 21767 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,10883])
    ⟨p2,p10883,True.intro⟩ (by decide +kernel)

theorem p21773 : Nat.Prime 21773 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5443])
    ⟨p2,p2,p5443,True.intro⟩ (by decide +kernel)

theorem p21803 : Nat.Prime 21803 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,991])
    ⟨p2,p11,p991,True.intro⟩ (by decide +kernel)

theorem p21817 : Nat.Prime 21817 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,3,101])
    ⟨p2,p2,p2,p3,p3,p3,p101,True.intro⟩ (by decide +kernel)

theorem p21839 : Nat.Prime 21839 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,61,179])
    ⟨p2,p61,p179,True.intro⟩ (by decide +kernel)

theorem p21841 : Nat.Prime 21841 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,3,5,7,13])
    ⟨p2,p2,p2,p2,p3,p5,p7,p13,True.intro⟩ (by decide +kernel)

theorem p21851 : Nat.Prime 21851 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,5,19,23])
    ⟨p2,p5,p5,p19,p23,True.intro⟩ (by decide +kernel)

theorem p21863 : Nat.Prime 21863 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,643])
    ⟨p2,p17,p643,True.intro⟩ (by decide +kernel)

theorem p21893 : Nat.Prime 21893 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,421])
    ⟨p2,p2,p13,p421,True.intro⟩ (by decide +kernel)

theorem p21911 : Nat.Prime 21911 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,7,313])
    ⟨p2,p5,p7,p313,True.intro⟩ (by decide +kernel)

theorem p21929 : Nat.Prime 21929 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2741])
    ⟨p2,p2,p2,p2741,True.intro⟩ (by decide +kernel)

theorem p21937 : Nat.Prime 21937 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,457])
    ⟨p2,p2,p2,p2,p3,p457,True.intro⟩ (by decide +kernel)

theorem p21997 : Nat.Prime 21997 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,3,13,47])
    ⟨p2,p2,p3,p3,p13,p47,True.intro⟩ (by decide +kernel)

theorem p22003 : Nat.Prime 22003 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,19,193])
    ⟨p2,p3,p19,p193,True.intro⟩ (by decide +kernel)

theorem p22027 : Nat.Prime 22027 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3671])
    ⟨p2,p3,p3671,True.intro⟩ (by decide +kernel)

theorem p22031 : Nat.Prime 22031 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,2203])
    ⟨p2,p5,p2203,True.intro⟩ (by decide +kernel)

theorem p22037 : Nat.Prime 22037 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,787])
    ⟨p2,p2,p7,p787,True.intro⟩ (by decide +kernel)

theorem p22051 : Nat.Prime 22051 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,5,7,7])
    ⟨p2,p3,p3,p5,p5,p7,p7,True.intro⟩ (by decide +kernel)

theorem p22109 : Nat.Prime 22109 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5527])
    ⟨p2,p2,p5527,True.intro⟩ (by decide +kernel)

theorem p22123 : Nat.Prime 22123 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,1229])
    ⟨p2,p3,p3,p1229,True.intro⟩ (by decide +kernel)

theorem p22133 : Nat.Prime 22133 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,503])
    ⟨p2,p2,p11,p503,True.intro⟩ (by decide +kernel)

theorem p22153 : Nat.Prime 22153 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,13,71])
    ⟨p2,p2,p2,p3,p13,p71,True.intro⟩ (by decide +kernel)

theorem p22159 : Nat.Prime 22159 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,1231])
    ⟨p2,p3,p3,p1231,True.intro⟩ (by decide +kernel)

theorem p22171 : Nat.Prime 22171 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,739])
    ⟨p2,p3,p5,p739,True.intro⟩ (by decide +kernel)

theorem p22259 : Nat.Prime 22259 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,31,359])
    ⟨p2,p31,p359,True.intro⟩ (by decide +kernel)

theorem p22271 : Nat.Prime 22271 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,17,131])
    ⟨p2,p5,p17,p131,True.intro⟩ (by decide +kernel)

theorem p22273 : Nat.Prime 22273 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,2,2,2,3,29])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p29,True.intro⟩ (by decide +kernel)

theorem p22283 : Nat.Prime 22283 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13,857])
    ⟨p2,p13,p857,True.intro⟩ (by decide +kernel)

theorem p22303 : Nat.Prime 22303 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,3,7,59])
    ⟨p2,p3,p3,p3,p7,p59,True.intro⟩ (by decide +kernel)

theorem p22307 : Nat.Prime 22307 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,19,587])
    ⟨p2,p19,p587,True.intro⟩ (by decide +kernel)

theorem p22343 : Nat.Prime 22343 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11171])
    ⟨p2,p11171,True.intro⟩ (by decide +kernel)

theorem p22349 : Nat.Prime 22349 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,37,151])
    ⟨p2,p2,p37,p151,True.intro⟩ (by decide +kernel)

theorem p22367 : Nat.Prime 22367 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,53,211])
    ⟨p2,p53,p211,True.intro⟩ (by decide +kernel)

theorem p22381 : Nat.Prime 22381 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,3,5,373])
    ⟨p2,p2,p3,p5,p373,True.intro⟩ (by decide +kernel)

theorem p22391 : Nat.Prime 22391 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,2239])
    ⟨p2,p5,p2239,True.intro⟩ (by decide +kernel)

theorem p22397 : Nat.Prime 22397 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,509])
    ⟨p2,p2,p11,p509,True.intro⟩ (by decide +kernel)

theorem p22453 : Nat.Prime 22453 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,1871])
    ⟨p2,p2,p3,p1871,True.intro⟩ (by decide +kernel)

theorem p22501 : Nat.Prime 22501 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,5,5,5,5])
    ⟨p2,p2,p3,p3,p5,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p22531 : Nat.Prime 22531 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,751])
    ⟨p2,p3,p5,p751,True.intro⟩ (by decide +kernel)

theorem p22541 : Nat.Prime 22541 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,7,7,23])
    ⟨p2,p2,p5,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p22567 : Nat.Prime 22567 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3761])
    ⟨p2,p3,p3761,True.intro⟩ (by decide +kernel)

theorem p22619 : Nat.Prime 22619 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,43,263])
    ⟨p2,p43,p263,True.intro⟩ (by decide +kernel)

theorem p22621 : Nat.Prime 22621 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,13,29])
    ⟨p2,p2,p3,p5,p13,p29,True.intro⟩ (by decide +kernel)

theorem p22643 : Nat.Prime 22643 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11321])
    ⟨p2,p11321,True.intro⟩ (by decide +kernel)

theorem p22679 : Nat.Prime 22679 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,17,23,29])
    ⟨p2,p17,p23,p29,True.intro⟩ (by decide +kernel)

theorem p22697 : Nat.Prime 22697 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2837])
    ⟨p2,p2,p2,p2837,True.intro⟩ (by decide +kernel)

theorem p22721 : Nat.Prime 22721 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,5,71])
    ⟨p2,p2,p2,p2,p2,p2,p5,p71,True.intro⟩ (by decide +kernel)

theorem p22739 : Nat.Prime 22739 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11369])
    ⟨p2,p11369,True.intro⟩ (by decide +kernel)

theorem p22751 : Nat.Prime 22751 :=
  prime_packet (g:=21) (width:=16) (qs:=[2,5,5,5,7,13])
    ⟨p2,p5,p5,p5,p7,p13,True.intro⟩ (by decide +kernel)

theorem p22783 : Nat.Prime 22783 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3797])
    ⟨p2,p3,p3797,True.intro⟩ (by decide +kernel)

theorem p22787 : Nat.Prime 22787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11393])
    ⟨p2,p11393,True.intro⟩ (by decide +kernel)

theorem p22807 : Nat.Prime 22807 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,7,181])
    ⟨p2,p3,p3,p7,p181,True.intro⟩ (by decide +kernel)

theorem p22811 : Nat.Prime 22811 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,2281])
    ⟨p2,p5,p2281,True.intro⟩ (by decide +kernel)

theorem p22853 : Nat.Prime 22853 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,29,197])
    ⟨p2,p2,p29,p197,True.intro⟩ (by decide +kernel)

theorem p22859 : Nat.Prime 22859 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,1039])
    ⟨p2,p11,p1039,True.intro⟩ (by decide +kernel)

theorem p22871 : Nat.Prime 22871 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,2287])
    ⟨p2,p5,p2287,True.intro⟩ (by decide +kernel)

theorem p22877 : Nat.Prime 22877 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,19,43])
    ⟨p2,p2,p7,p19,p43,True.intro⟩ (by decide +kernel)

theorem p22907 : Nat.Prime 22907 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,881])
    ⟨p2,p13,p881,True.intro⟩ (by decide +kernel)

theorem p22937 : Nat.Prime 22937 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,47,61])
    ⟨p2,p2,p2,p47,p61,True.intro⟩ (by decide +kernel)

theorem p22943 : Nat.Prime 22943 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11471])
    ⟨p2,p11471,True.intro⟩ (by decide +kernel)

theorem p22963 : Nat.Prime 22963 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,43,89])
    ⟨p2,p3,p43,p89,True.intro⟩ (by decide +kernel)

theorem p22973 : Nat.Prime 22973 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5743])
    ⟨p2,p2,p5743,True.intro⟩ (by decide +kernel)

theorem p22993 : Nat.Prime 22993 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,479])
    ⟨p2,p2,p2,p2,p3,p479,True.intro⟩ (by decide +kernel)

theorem p23011 : Nat.Prime 23011 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,5,13,59])
    ⟨p2,p3,p5,p13,p59,True.intro⟩ (by decide +kernel)

theorem p23017 : Nat.Prime 23017 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,7,137])
    ⟨p2,p2,p2,p3,p7,p137,True.intro⟩ (by decide +kernel)

theorem p23027 : Nat.Prime 23027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,29,397])
    ⟨p2,p29,p397,True.intro⟩ (by decide +kernel)

theorem p23029 : Nat.Prime 23029 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,19,101])
    ⟨p2,p2,p3,p19,p101,True.intro⟩ (by decide +kernel)

theorem p23039 : Nat.Prime 23039 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,11519])
    ⟨p2,p11519,True.intro⟩ (by decide +kernel)

theorem p23057 : Nat.Prime 23057 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,11,131])
    ⟨p2,p2,p2,p2,p11,p131,True.intro⟩ (by decide +kernel)

theorem p23059 : Nat.Prime 23059 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,7,61])
    ⟨p2,p3,p3,p3,p7,p61,True.intro⟩ (by decide +kernel)

theorem p23071 : Nat.Prime 23071 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,769])
    ⟨p2,p3,p5,p769,True.intro⟩ (by decide +kernel)

theorem p23081 : Nat.Prime 23081 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,577])
    ⟨p2,p2,p2,p5,p577,True.intro⟩ (by decide +kernel)

theorem p23087 : Nat.Prime 23087 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,17,97])
    ⟨p2,p7,p17,p97,True.intro⟩ (by decide +kernel)

theorem p23099 : Nat.Prime 23099 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11549])
    ⟨p2,p11549,True.intro⟩ (by decide +kernel)

theorem p23143 : Nat.Prime 23143 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,7,19,29])
    ⟨p2,p3,p7,p19,p29,True.intro⟩ (by decide +kernel)

theorem p23167 : Nat.Prime 23167 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,11,13])
    ⟨p2,p3,p3,p3,p3,p11,p13,True.intro⟩ (by decide +kernel)

theorem p23189 : Nat.Prime 23189 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,11,17,31])
    ⟨p2,p2,p11,p17,p31,True.intro⟩ (by decide +kernel)

theorem p23197 : Nat.Prime 23197 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1933])
    ⟨p2,p2,p3,p1933,True.intro⟩ (by decide +kernel)

theorem p23203 : Nat.Prime 23203 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1289])
    ⟨p2,p3,p3,p1289,True.intro⟩ (by decide +kernel)

theorem p23227 : Nat.Prime 23227 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,7,79])
    ⟨p2,p3,p7,p7,p79,True.intro⟩ (by decide +kernel)

theorem p23279 : Nat.Prime 23279 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,103,113])
    ⟨p2,p103,p113,True.intro⟩ (by decide +kernel)

theorem p23297 : Nat.Prime 23297 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,2,7,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p7,p13,True.intro⟩ (by decide +kernel)

theorem p23311 : Nat.Prime 23311 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,7,37])
    ⟨p2,p3,p3,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p23321 : Nat.Prime 23321 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,11,53])
    ⟨p2,p2,p2,p5,p11,p53,True.intro⟩ (by decide +kernel)

theorem p23333 : Nat.Prime 23333 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,19,307])
    ⟨p2,p2,p19,p307,True.intro⟩ (by decide +kernel)

theorem p23339 : Nat.Prime 23339 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1667])
    ⟨p2,p7,p1667,True.intro⟩ (by decide +kernel)

theorem p23369 : Nat.Prime 23369 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,23,127])
    ⟨p2,p2,p2,p23,p127,True.intro⟩ (by decide +kernel)

theorem p23371 : Nat.Prime 23371 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,19,41])
    ⟨p2,p3,p5,p19,p41,True.intro⟩ (by decide +kernel)

theorem p23399 : Nat.Prime 23399 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,11699])
    ⟨p2,p11699,True.intro⟩ (by decide +kernel)

theorem p23417 : Nat.Prime 23417 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2927])
    ⟨p2,p2,p2,p2927,True.intro⟩ (by decide +kernel)

theorem p23447 : Nat.Prime 23447 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,19,617])
    ⟨p2,p19,p617,True.intro⟩ (by decide +kernel)

theorem p23473 : Nat.Prime 23473 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,163])
    ⟨p2,p2,p2,p2,p3,p3,p163,True.intro⟩ (by decide +kernel)

theorem p23537 : Nat.Prime 23537 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1471])
    ⟨p2,p2,p2,p2,p1471,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
