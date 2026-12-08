import AllSquareTriples
import TripleFullP000
import TripleFullP004
import TripleFullP002
import TripleFullP040
import TripleFullP001
import TripleFullP006
import TripleFullP009
import TripleFullP007
import TripleFullP005
import TripleFullP025
import TripleFullP031
import TripleFullP021
import TripleFullP010
import TripleFullP015
import TripleFullP003
import TripleFullP012
import TripleFullP011
import TripleFullP008
import TripleFullP017
import TripleFullP022
import TripleFullP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p182057 : Nat.Prime 182057 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,3251])
    ⟨p2,p2,p2,p7,p3251,True.intro⟩ (by decide +kernel)

theorem p182059 : Nat.Prime 182059 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,19,1597])
    ⟨p2,p3,p19,p1597,True.intro⟩ (by decide +kernel)

theorem p182639 : Nat.Prime 182639 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,53,1723])
    ⟨p2,p53,p1723,True.intro⟩ (by decide +kernel)

theorem p182747 : Nat.Prime 182747 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,91373])
    ⟨p2,p91373,True.intro⟩ (by decide +kernel)

theorem p182887 : Nat.Prime 182887 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,11,17,163])
    ⟨p2,p3,p11,p17,p163,True.intro⟩ (by decide +kernel)

theorem p182899 : Nat.Prime 182899 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,3,3,3,1129])
    ⟨p2,p3,p3,p3,p3,p1129,True.intro⟩ (by decide +kernel)

theorem p183247 : Nat.Prime 183247 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,4363])
    ⟨p2,p3,p7,p4363,True.intro⟩ (by decide +kernel)

theorem p183263 : Nat.Prime 183263 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,91631])
    ⟨p2,p91631,True.intro⟩ (by decide +kernel)

theorem p183577 : Nat.Prime 183577 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,7649])
    ⟨p2,p2,p2,p3,p7649,True.intro⟩ (by decide +kernel)

theorem p183713 : Nat.Prime 183713 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,5741])
    ⟨p2,p2,p2,p2,p2,p5741,True.intro⟩ (by decide +kernel)

theorem p184199 : Nat.Prime 184199 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,7,59,223])
    ⟨p2,p7,p59,p223,True.intro⟩ (by decide +kernel)

theorem p184231 : Nat.Prime 184231 :=
  prime_packet (g:=12) (width:=19) (qs:=[2,3,3,5,23,89])
    ⟨p2,p3,p3,p5,p23,p89,True.intro⟩ (by decide +kernel)

theorem p184273 : Nat.Prime 184273 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,11,349])
    ⟨p2,p2,p2,p2,p3,p11,p349,True.intro⟩ (by decide +kernel)

theorem p184337 : Nat.Prime 184337 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,41,281])
    ⟨p2,p2,p2,p2,p41,p281,True.intro⟩ (by decide +kernel)

theorem p184351 : Nat.Prime 184351 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5,1229])
    ⟨p2,p3,p5,p5,p1229,True.intro⟩ (by decide +kernel)

theorem p184523 : Nat.Prime 184523 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,47,151])
    ⟨p2,p13,p47,p151,True.intro⟩ (by decide +kernel)

theorem p184553 : Nat.Prime 184553 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,17,23,59])
    ⟨p2,p2,p2,p17,p23,p59,True.intro⟩ (by decide +kernel)

theorem p184567 : Nat.Prime 184567 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,19,1619])
    ⟨p2,p3,p19,p1619,True.intro⟩ (by decide +kernel)

theorem p184703 : Nat.Prime 184703 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,79,167])
    ⟨p2,p7,p79,p167,True.intro⟩ (by decide +kernel)

theorem p184967 : Nat.Prime 184967 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,23,4021])
    ⟨p2,p23,p4021,True.intro⟩ (by decide +kernel)

theorem p185063 : Nat.Prime 185063 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,5443])
    ⟨p2,p17,p5443,True.intro⟩ (by decide +kernel)

theorem p185077 : Nat.Prime 185077 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,3,53,97])
    ⟨p2,p2,p3,p3,p53,p97,True.intro⟩ (by decide +kernel)

theorem p185099 : Nat.Prime 185099 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,19,4871])
    ⟨p2,p19,p4871,True.intro⟩ (by decide +kernel)

theorem p185183 : Nat.Prime 185183 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,53,1747])
    ⟨p2,p53,p1747,True.intro⟩ (by decide +kernel)

theorem p185323 : Nat.Prime 185323 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,67,461])
    ⟨p2,p3,p67,p461,True.intro⟩ (by decide +kernel)

theorem p185359 : Nat.Prime 185359 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,30893])
    ⟨p2,p3,p30893,True.intro⟩ (by decide +kernel)

theorem p185749 : Nat.Prime 185749 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,23,673])
    ⟨p2,p2,p3,p23,p673,True.intro⟩ (by decide +kernel)

theorem p185789 : Nat.Prime 185789 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,46447])
    ⟨p2,p2,p46447,True.intro⟩ (by decide +kernel)

theorem p185849 : Nat.Prime 185849 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,13,1787])
    ⟨p2,p2,p2,p13,p1787,True.intro⟩ (by decide +kernel)

theorem p186019 : Nat.Prime 186019 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,7,43,103])
    ⟨p2,p3,p7,p43,p103,True.intro⟩ (by decide +kernel)

theorem p186247 : Nat.Prime 186247 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,3,3449])
    ⟨p2,p3,p3,p3,p3449,True.intro⟩ (by decide +kernel)

theorem p186271 : Nat.Prime 186271 :=
  prime_packet (g:=12) (width:=19) (qs:=[2,3,5,7,887])
    ⟨p2,p3,p5,p7,p887,True.intro⟩ (by decide +kernel)

theorem p186311 : Nat.Prime 186311 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,5,31,601])
    ⟨p2,p5,p31,p601,True.intro⟩ (by decide +kernel)

theorem p186451 : Nat.Prime 186451 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5,11,113])
    ⟨p2,p3,p5,p5,p11,p113,True.intro⟩ (by decide +kernel)

theorem p186569 : Nat.Prime 186569 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,23321])
    ⟨p2,p2,p2,p23321,True.intro⟩ (by decide +kernel)

theorem p186689 : Nat.Prime 186689 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2917])
    ⟨p2,p2,p2,p2,p2,p2,p2917,True.intro⟩ (by decide +kernel)

theorem p186743 : Nat.Prime 186743 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,93371])
    ⟨p2,p93371,True.intro⟩ (by decide +kernel)

theorem p187163 : Nat.Prime 187163 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,93581])
    ⟨p2,p93581,True.intro⟩ (by decide +kernel)

theorem p187193 : Nat.Prime 187193 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,23399])
    ⟨p2,p2,p2,p23399,True.intro⟩ (by decide +kernel)

theorem p187339 : Nat.Prime 187339 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,31223])
    ⟨p2,p3,p31223,True.intro⟩ (by decide +kernel)

theorem p187463 : Nat.Prime 187463 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,8521])
    ⟨p2,p11,p8521,True.intro⟩ (by decide +kernel)

theorem p187469 : Nat.Prime 187469 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,46867])
    ⟨p2,p2,p46867,True.intro⟩ (by decide +kernel)

theorem p187513 : Nat.Prime 187513 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,13,601])
    ⟨p2,p2,p2,p3,p13,p601,True.intro⟩ (by decide +kernel)

theorem p187559 : Nat.Prime 187559 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,7,13397])
    ⟨p2,p7,p13397,True.intro⟩ (by decide +kernel)

theorem p187927 : Nat.Prime 187927 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,31321])
    ⟨p2,p3,p31321,True.intro⟩ (by decide +kernel)

theorem p188483 : Nat.Prime 188483 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,13463])
    ⟨p2,p7,p13463,True.intro⟩ (by decide +kernel)

theorem p188693 : Nat.Prime 188693 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,23,293])
    ⟨p2,p2,p7,p23,p293,True.intro⟩ (by decide +kernel)

theorem p188863 : Nat.Prime 188863 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,31477])
    ⟨p2,p3,p31477,True.intro⟩ (by decide +kernel)

theorem p188999 : Nat.Prime 188999 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,53,1783])
    ⟨p2,p53,p1783,True.intro⟩ (by decide +kernel)

theorem p189041 : Nat.Prime 189041 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,2,5,17,139])
    ⟨p2,p2,p2,p2,p5,p17,p139,True.intro⟩ (by decide +kernel)

theorem p189067 : Nat.Prime 189067 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,31511])
    ⟨p2,p3,p31511,True.intro⟩ (by decide +kernel)

theorem p189199 : Nat.Prime 189199 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,23,457])
    ⟨p2,p3,p3,p23,p457,True.intro⟩ (by decide +kernel)

theorem p189701 : Nat.Prime 189701 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,7,271])
    ⟨p2,p2,p5,p5,p7,p271,True.intro⟩ (by decide +kernel)

theorem p189713 : Nat.Prime 189713 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,71,167])
    ⟨p2,p2,p2,p2,p71,p167,True.intro⟩ (by decide +kernel)

theorem p189733 : Nat.Prime 189733 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,97,163])
    ⟨p2,p2,p3,p97,p163,True.intro⟩ (by decide +kernel)

theorem p189767 : Nat.Prime 189767 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,239,397])
    ⟨p2,p239,p397,True.intro⟩ (by decide +kernel)

theorem p189797 : Nat.Prime 189797 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,23,2063])
    ⟨p2,p2,p23,p2063,True.intro⟩ (by decide +kernel)

theorem p189817 : Nat.Prime 189817 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,11,719])
    ⟨p2,p2,p2,p3,p11,p719,True.intro⟩ (by decide +kernel)

theorem p189859 : Nat.Prime 189859 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,31643])
    ⟨p2,p3,p31643,True.intro⟩ (by decide +kernel)

theorem p190207 : Nat.Prime 190207 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,10567])
    ⟨p2,p3,p3,p10567,True.intro⟩ (by decide +kernel)

theorem p190249 : Nat.Prime 190249 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,3,7927])
    ⟨p2,p2,p2,p3,p7927,True.intro⟩ (by decide +kernel)

theorem p190367 : Nat.Prime 190367 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,17,509])
    ⟨p2,p11,p17,p509,True.intro⟩ (by decide +kernel)

theorem p190783 : Nat.Prime 190783 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,3533])
    ⟨p2,p3,p3,p3,p3533,True.intro⟩ (by decide +kernel)

theorem p190787 : Nat.Prime 190787 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,95393])
    ⟨p2,p95393,True.intro⟩ (by decide +kernel)

theorem p190793 : Nat.Prime 190793 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,3407])
    ⟨p2,p2,p2,p7,p3407,True.intro⟩ (by decide +kernel)

theorem p191021 : Nat.Prime 191021 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,9551])
    ⟨p2,p2,p5,p9551,True.intro⟩ (by decide +kernel)

theorem p191137 : Nat.Prime 191137 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,2,2,3,11,181])
    ⟨p2,p2,p2,p2,p2,p3,p11,p181,True.intro⟩ (by decide +kernel)

theorem p191467 : Nat.Prime 191467 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,11,967])
    ⟨p2,p3,p3,p11,p967,True.intro⟩ (by decide +kernel)

theorem p191507 : Nat.Prime 191507 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,13679])
    ⟨p2,p7,p13679,True.intro⟩ (by decide +kernel)

theorem p191699 : Nat.Prime 191699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,73,101])
    ⟨p2,p13,p73,p101,True.intro⟩ (by decide +kernel)

theorem p191749 : Nat.Prime 191749 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,19,29,29])
    ⟨p2,p2,p3,p19,p29,p29,True.intro⟩ (by decide +kernel)

theorem p191903 : Nat.Prime 191903 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,229,419])
    ⟨p2,p229,p419,True.intro⟩ (by decide +kernel)

theorem p192007 : Nat.Prime 192007 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,10667])
    ⟨p2,p3,p3,p10667,True.intro⟩ (by decide +kernel)

theorem p192103 : Nat.Prime 192103 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,101,317])
    ⟨p2,p3,p101,p317,True.intro⟩ (by decide +kernel)

theorem p192347 : Nat.Prime 192347 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,11,1249])
    ⟨p2,p7,p11,p1249,True.intro⟩ (by decide +kernel)

theorem p192529 : Nat.Prime 192529 :=
  prime_packet (g:=22) (width:=19) (qs:=[2,2,2,2,3,3,7,191])
    ⟨p2,p2,p2,p2,p3,p3,p7,p191,True.intro⟩ (by decide +kernel)

theorem p192539 : Nat.Prime 192539 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,96269])
    ⟨p2,p96269,True.intro⟩ (by decide +kernel)

theorem p192587 : Nat.Prime 192587 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,96293])
    ⟨p2,p96293,True.intro⟩ (by decide +kernel)

theorem p192817 : Nat.Prime 192817 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,3,13,103])
    ⟨p2,p2,p2,p2,p3,p3,p13,p103,True.intro⟩ (by decide +kernel)

theorem p193073 : Nat.Prime 193073 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,11,1097])
    ⟨p2,p2,p2,p2,p11,p1097,True.intro⟩ (by decide +kernel)

theorem p193771 : Nat.Prime 193771 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,2153])
    ⟨p2,p3,p3,p5,p2153,True.intro⟩ (by decide +kernel)

theorem p193883 : Nat.Prime 193883 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,7457])
    ⟨p2,p13,p7457,True.intro⟩ (by decide +kernel)

theorem p194027 : Nat.Prime 194027 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,13859])
    ⟨p2,p7,p13859,True.intro⟩ (by decide +kernel)

theorem p194071 : Nat.Prime 194071 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,6469])
    ⟨p2,p3,p5,p6469,True.intro⟩ (by decide +kernel)

theorem p194083 : Nat.Prime 194083 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,7,4621])
    ⟨p2,p3,p7,p4621,True.intro⟩ (by decide +kernel)

theorem p194521 : Nat.Prime 194521 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,3,5,1621])
    ⟨p2,p2,p2,p3,p5,p1621,True.intro⟩ (by decide +kernel)

theorem p194813 : Nat.Prime 194813 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,113,431])
    ⟨p2,p2,p113,p431,True.intro⟩ (by decide +kernel)

theorem p194839 : Nat.Prime 194839 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,4639])
    ⟨p2,p3,p7,p4639,True.intro⟩ (by decide +kernel)

theorem p194867 : Nat.Prime 194867 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,31,449])
    ⟨p2,p7,p31,p449,True.intro⟩ (by decide +kernel)

theorem p194899 : Nat.Prime 194899 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,11,2953])
    ⟨p2,p3,p11,p2953,True.intro⟩ (by decide +kernel)

theorem p195121 : Nat.Prime 195121 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,2,3,3,5,271])
    ⟨p2,p2,p2,p2,p3,p3,p5,p271,True.intro⟩ (by decide +kernel)

theorem p195277 : Nat.Prime 195277 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,16273])
    ⟨p2,p2,p3,p16273,True.intro⟩ (by decide +kernel)

theorem p195353 : Nat.Prime 195353 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,24419])
    ⟨p2,p2,p2,p24419,True.intro⟩ (by decide +kernel)

theorem p195443 : Nat.Prime 195443 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,7517])
    ⟨p2,p13,p7517,True.intro⟩ (by decide +kernel)

theorem p195967 : Nat.Prime 195967 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,3,19,191])
    ⟨p2,p3,p3,p3,p19,p191,True.intro⟩ (by decide +kernel)

theorem p195971 : Nat.Prime 195971 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,5,19597])
    ⟨p2,p5,p19597,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
