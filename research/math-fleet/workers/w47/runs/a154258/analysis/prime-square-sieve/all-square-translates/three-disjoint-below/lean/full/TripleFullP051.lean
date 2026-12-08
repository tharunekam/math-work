import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP042
import TripleFullP020
import TripleFullP003
import TripleFullP008
import TripleFullP016
import TripleFullP014
import TripleFullP004
import TripleFullP027
import TripleFullP002
import TripleFullP005
import TripleFullP033
import TripleFullP018
import TripleFullP028
import TripleFullP007
import TripleFullP009
import TripleFullP013
import TripleFullP043
import TripleFullP017
import TripleFullP012
import TripleFullP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p211271 : Nat.Prime 211271 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,37,571])
    ⟨p2,p5,p37,p571,True.intro⟩ (by decide +kernel)

theorem p211663 : Nat.Prime 211663 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,11,1069])
    ⟨p2,p3,p3,p11,p1069,True.intro⟩ (by decide +kernel)

theorem p211801 : Nat.Prime 211801 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,3,5,5,353])
    ⟨p2,p2,p2,p3,p5,p5,p353,True.intro⟩ (by decide +kernel)

theorem p211889 : Nat.Prime 211889 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,17,19,41])
    ⟨p2,p2,p2,p2,p17,p19,p41,True.intro⟩ (by decide +kernel)

theorem p211969 : Nat.Prime 211969 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p23,True.intro⟩ (by decide +kernel)

theorem p212867 : Nat.Prime 212867 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,106433])
    ⟨p2,p106433,True.intro⟩ (by decide +kernel)

theorem p212873 : Nat.Prime 212873 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,11,41,59])
    ⟨p2,p2,p2,p11,p41,p59,True.intro⟩ (by decide +kernel)

theorem p212909 : Nat.Prime 212909 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,31,101])
    ⟨p2,p2,p17,p31,p101,True.intro⟩ (by decide +kernel)

theorem p213131 : Nat.Prime 213131 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,21313])
    ⟨p2,p5,p21313,True.intro⟩ (by decide +kernel)

theorem p213209 : Nat.Prime 213209 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,29,919])
    ⟨p2,p2,p2,p29,p919,True.intro⟩ (by decide +kernel)

theorem p213217 : Nat.Prime 213217 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,3,2221])
    ⟨p2,p2,p2,p2,p2,p3,p2221,True.intro⟩ (by decide +kernel)

theorem p213229 : Nat.Prime 213229 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,5923])
    ⟨p2,p2,p3,p3,p5923,True.intro⟩ (by decide +kernel)

theorem p213263 : Nat.Prime 213263 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,15233])
    ⟨p2,p7,p15233,True.intro⟩ (by decide +kernel)

theorem p213281 : Nat.Prime 213281 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5,31,43])
    ⟨p2,p2,p2,p2,p2,p5,p31,p43,True.intro⟩ (by decide +kernel)

theorem p213383 : Nat.Prime 213383 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,13,29,283])
    ⟨p2,p13,p29,p283,True.intro⟩ (by decide +kernel)

theorem p213467 : Nat.Prime 213467 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,31,313])
    ⟨p2,p11,p31,p313,True.intro⟩ (by decide +kernel)

theorem p213949 : Nat.Prime 213949 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,7,283])
    ⟨p2,p2,p3,p3,p3,p7,p283,True.intro⟩ (by decide +kernel)

theorem p214043 : Nat.Prime 214043 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,107021])
    ⟨p2,p107021,True.intro⟩ (by decide +kernel)

theorem p214091 : Nat.Prime 214091 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,79,271])
    ⟨p2,p5,p79,p271,True.intro⟩ (by decide +kernel)

theorem p214363 : Nat.Prime 214363 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,3,11909])
    ⟨p2,p3,p3,p11909,True.intro⟩ (by decide +kernel)

theorem p214651 : Nat.Prime 214651 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,3,5,5,53])
    ⟨p2,p3,p3,p3,p3,p5,p5,p53,True.intro⟩ (by decide +kernel)

theorem p214691 : Nat.Prime 214691 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,7,3067])
    ⟨p2,p5,p7,p3067,True.intro⟩ (by decide +kernel)

theorem p214759 : Nat.Prime 214759 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,41,97])
    ⟨p2,p3,p3,p3,p41,p97,True.intro⟩ (by decide +kernel)

theorem p214849 : Nat.Prime 214849 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,2,2,2,3,3,373])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p373,True.intro⟩ (by decide +kernel)

theorem p215317 : Nat.Prime 215317 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,5981])
    ⟨p2,p2,p3,p3,p5981,True.intro⟩ (by decide +kernel)

theorem p215737 : Nat.Prime 215737 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,89,101])
    ⟨p2,p2,p2,p3,p89,p101,True.intro⟩ (by decide +kernel)

theorem p215767 : Nat.Prime 215767 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,11987])
    ⟨p2,p3,p3,p11987,True.intro⟩ (by decide +kernel)

theorem p215801 : Nat.Prime 215801 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,5,5,13,83])
    ⟨p2,p2,p2,p5,p5,p13,p83,True.intro⟩ (by decide +kernel)

theorem p215833 : Nat.Prime 215833 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,17,23,23])
    ⟨p2,p2,p2,p3,p17,p23,p23,True.intro⟩ (by decide +kernel)

theorem p215863 : Nat.Prime 215863 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,35977])
    ⟨p2,p3,p35977,True.intro⟩ (by decide +kernel)

theorem p215893 : Nat.Prime 215893 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,1999])
    ⟨p2,p2,p3,p3,p3,p1999,True.intro⟩ (by decide +kernel)

theorem p215921 : Nat.Prime 215921 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,2699])
    ⟨p2,p2,p2,p2,p5,p2699,True.intro⟩ (by decide +kernel)

theorem p216233 : Nat.Prime 216233 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,151,179])
    ⟨p2,p2,p2,p151,p179,True.intro⟩ (by decide +kernel)

theorem p216553 : Nat.Prime 216553 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,7,1289])
    ⟨p2,p2,p2,p3,p7,p1289,True.intro⟩ (by decide +kernel)

theorem p216607 : Nat.Prime 216607 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,13,2777])
    ⟨p2,p3,p13,p2777,True.intro⟩ (by decide +kernel)

theorem p216917 : Nat.Prime 216917 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,61,127])
    ⟨p2,p2,p7,p61,p127,True.intro⟩ (by decide +kernel)

theorem p216967 : Nat.Prime 216967 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,36161])
    ⟨p2,p3,p36161,True.intro⟩ (by decide +kernel)

theorem p217117 : Nat.Prime 217117 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,37,163])
    ⟨p2,p2,p3,p3,p37,p163,True.intro⟩ (by decide +kernel)

theorem p217337 : Nat.Prime 217337 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,3881])
    ⟨p2,p2,p2,p7,p3881,True.intro⟩ (by decide +kernel)

theorem p217369 : Nat.Prime 217369 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,3,3,3019])
    ⟨p2,p2,p2,p3,p3,p3019,True.intro⟩ (by decide +kernel)

theorem p218069 : Nat.Prime 218069 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,54517])
    ⟨p2,p2,p54517,True.intro⟩ (by decide +kernel)

theorem p218227 : Nat.Prime 218227 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,37,983])
    ⟨p2,p3,p37,p983,True.intro⟩ (by decide +kernel)

theorem p218287 : Nat.Prime 218287 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,67,181])
    ⟨p2,p3,p3,p67,p181,True.intro⟩ (by decide +kernel)

theorem p218381 : Nat.Prime 218381 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,61,179])
    ⟨p2,p2,p5,p61,p179,True.intro⟩ (by decide +kernel)

theorem p218417 : Nat.Prime 218417 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,11,17,73])
    ⟨p2,p2,p2,p2,p11,p17,p73,True.intro⟩ (by decide +kernel)

theorem p218677 : Nat.Prime 218677 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,18223])
    ⟨p2,p2,p3,p18223,True.intro⟩ (by decide +kernel)

theorem p219169 : Nat.Prime 219169 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,3,761])
    ⟨p2,p2,p2,p2,p2,p3,p3,p761,True.intro⟩ (by decide +kernel)

theorem p219437 : Nat.Prime 219437 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,17,461])
    ⟨p2,p2,p7,p17,p461,True.intro⟩ (by decide +kernel)

theorem p219547 : Nat.Prime 219547 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,12197])
    ⟨p2,p3,p3,p12197,True.intro⟩ (by decide +kernel)

theorem p220123 : Nat.Prime 220123 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,7,1747])
    ⟨p2,p3,p3,p7,p1747,True.intro⟩ (by decide +kernel)

theorem p220301 : Nat.Prime 220301 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,2203])
    ⟨p2,p2,p5,p5,p2203,True.intro⟩ (by decide +kernel)

theorem p220573 : Nat.Prime 220573 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,11,557])
    ⟨p2,p2,p3,p3,p11,p557,True.intro⟩ (by decide +kernel)

theorem p220897 : Nat.Prime 220897 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,3,3,13,59])
    ⟨p2,p2,p2,p2,p2,p3,p3,p13,p59,True.intro⟩ (by decide +kernel)

theorem p220907 : Nat.Prime 220907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,31,509])
    ⟨p2,p7,p31,p509,True.intro⟩ (by decide +kernel)

theorem p221093 : Nat.Prime 221093 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,31,1783])
    ⟨p2,p2,p31,p1783,True.intro⟩ (by decide +kernel)

theorem p221201 : Nat.Prime 221201 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,2,5,5,7,79])
    ⟨p2,p2,p2,p2,p5,p5,p7,p79,True.intro⟩ (by decide +kernel)

theorem p221453 : Nat.Prime 221453 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,7,11,719])
    ⟨p2,p2,p7,p11,p719,True.intro⟩ (by decide +kernel)

theorem p221621 : Nat.Prime 221621 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,7,1583])
    ⟨p2,p2,p5,p7,p1583,True.intro⟩ (by decide +kernel)

theorem p221999 : Nat.Prime 221999 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,7,101,157])
    ⟨p2,p7,p101,p157,True.intro⟩ (by decide +kernel)

theorem p222113 : Nat.Prime 222113 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,11,631])
    ⟨p2,p2,p2,p2,p2,p11,p631,True.intro⟩ (by decide +kernel)

theorem p222367 : Nat.Prime 222367 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,37061])
    ⟨p2,p3,p37061,True.intro⟩ (by decide +kernel)

theorem p222643 : Nat.Prime 222643 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,7,19,31])
    ⟨p2,p3,p3,p3,p7,p19,p31,True.intro⟩ (by decide +kernel)

theorem p222659 : Nat.Prime 222659 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,163,683])
    ⟨p2,p163,p683,True.intro⟩ (by decide +kernel)

theorem p222877 : Nat.Prime 222877 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,41,151])
    ⟨p2,p2,p3,p3,p41,p151,True.intro⟩ (by decide +kernel)

theorem p222979 : Nat.Prime 222979 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,5309])
    ⟨p2,p3,p7,p5309,True.intro⟩ (by decide +kernel)

theorem p223049 : Nat.Prime 223049 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,7,569])
    ⟨p2,p2,p2,p7,p7,p569,True.intro⟩ (by decide +kernel)

theorem p223441 : Nat.Prime 223441 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,2,3,5,7,7,19])
    ⟨p2,p2,p2,p2,p3,p5,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p223711 : Nat.Prime 223711 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,7457])
    ⟨p2,p3,p5,p7457,True.intro⟩ (by decide +kernel)

theorem p223939 : Nat.Prime 223939 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,3,3,3,11,13,29])
    ⟨p2,p3,p3,p3,p11,p13,p29,True.intro⟩ (by decide +kernel)

theorem p224261 : Nat.Prime 224261 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,11213])
    ⟨p2,p2,p5,p11213,True.intro⟩ (by decide +kernel)

theorem p224363 : Nat.Prime 224363 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,112181])
    ⟨p2,p112181,True.intro⟩ (by decide +kernel)

theorem p224699 : Nat.Prime 224699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,112349])
    ⟨p2,p112349,True.intro⟩ (by decide +kernel)

theorem p224729 : Nat.Prime 224729 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,4013])
    ⟨p2,p2,p2,p7,p4013,True.intro⟩ (by decide +kernel)

theorem p224897 : Nat.Prime 224897 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,7,251])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p251,True.intro⟩ (by decide +kernel)

theorem p224977 : Nat.Prime 224977 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,43,109])
    ⟨p2,p2,p2,p2,p3,p43,p109,True.intro⟩ (by decide +kernel)

theorem p225133 : Nat.Prime 225133 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,73,257])
    ⟨p2,p2,p3,p73,p257,True.intro⟩ (by decide +kernel)

theorem p225779 : Nat.Prime 225779 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,16127])
    ⟨p2,p7,p16127,True.intro⟩ (by decide +kernel)

theorem p225821 : Nat.Prime 225821 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,5,7,1613])
    ⟨p2,p2,p5,p7,p1613,True.intro⟩ (by decide +kernel)

theorem p225931 : Nat.Prime 225931 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,17,443])
    ⟨p2,p3,p5,p17,p443,True.intro⟩ (by decide +kernel)

theorem p226007 : Nat.Prime 226007 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,10273])
    ⟨p2,p11,p10273,True.intro⟩ (by decide +kernel)

theorem p226103 : Nat.Prime 226103 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,113051])
    ⟨p2,p113051,True.intro⟩ (by decide +kernel)

theorem p227081 : Nat.Prime 227081 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,5,7,811])
    ⟨p2,p2,p2,p5,p7,p811,True.intro⟩ (by decide +kernel)

theorem p227189 : Nat.Prime 227189 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,13,17,257])
    ⟨p2,p2,p13,p17,p257,True.intro⟩ (by decide +kernel)

theorem p227303 : Nat.Prime 227303 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,29,3919])
    ⟨p2,p29,p3919,True.intro⟩ (by decide +kernel)

theorem p227453 : Nat.Prime 227453 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,101,563])
    ⟨p2,p2,p101,p563,True.intro⟩ (by decide +kernel)

theorem p227467 : Nat.Prime 227467 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,12637])
    ⟨p2,p3,p3,p12637,True.intro⟩ (by decide +kernel)

theorem p227473 : Nat.Prime 227473 :=
  prime_packet (g:=15) (width:=19) (qs:=[2,2,2,2,3,7,677])
    ⟨p2,p2,p2,p2,p3,p7,p677,True.intro⟩ (by decide +kernel)

theorem p227533 : Nat.Prime 227533 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,67,283])
    ⟨p2,p2,p3,p67,p283,True.intro⟩ (by decide +kernel)

theorem p227827 : Nat.Prime 227827 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,4219])
    ⟨p2,p3,p3,p3,p4219,True.intro⟩ (by decide +kernel)

theorem p228023 : Nat.Prime 228023 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,23,4957])
    ⟨p2,p23,p4957,True.intro⟩ (by decide +kernel)

theorem p228251 : Nat.Prime 228251 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,5,5,11,83])
    ⟨p2,p5,p5,p5,p11,p83,True.intro⟩ (by decide +kernel)

theorem p228461 : Nat.Prime 228461 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,11423])
    ⟨p2,p2,p5,p11423,True.intro⟩ (by decide +kernel)

theorem p228469 : Nat.Prime 228469 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,79,241])
    ⟨p2,p2,p3,p79,p241,True.intro⟩ (by decide +kernel)

theorem p228577 : Nat.Prime 228577 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,3,2381])
    ⟨p2,p2,p2,p2,p2,p3,p2381,True.intro⟩ (by decide +kernel)

theorem p228587 : Nat.Prime 228587 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,37,3089])
    ⟨p2,p37,p3089,True.intro⟩ (by decide +kernel)

theorem p228593 : Nat.Prime 228593 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,7,13,157])
    ⟨p2,p2,p2,p2,p7,p13,p157,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
