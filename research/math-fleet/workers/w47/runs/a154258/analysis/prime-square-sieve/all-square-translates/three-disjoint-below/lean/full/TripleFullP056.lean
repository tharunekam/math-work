import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP037
import TripleFullP025
import TripleFullP012
import TripleFullP005
import TripleFullP023
import TripleFullP038
import TripleFullP047
import TripleFullP004
import TripleFullP008
import TripleFullP007
import TripleFullP006
import TripleFullP003
import TripleFullP002
import TripleFullP021
import TripleFullP009
import TripleFullP032
import TripleFullP013
import TripleFullP018
import TripleFullP022
import TripleFullP026
import TripleFullP010
import TripleFullP033
import TripleFullP029

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p307267 : Nat.Prime 307267 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,83,617])
    ⟨p2,p3,p83,p617,True.intro⟩ (by decide +kernel)

theorem p308597 : Nat.Prime 308597 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,179,431])
    ⟨p2,p2,p179,p431,True.intro⟩ (by decide +kernel)

theorem p308851 : Nat.Prime 308851 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,3,5,5,29,71])
    ⟨p2,p3,p5,p5,p29,p71,True.intro⟩ (by decide +kernel)

theorem p309269 : Nat.Prime 309269 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,77317])
    ⟨p2,p2,p77317,True.intro⟩ (by decide +kernel)

theorem p309371 : Nat.Prime 309371 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,30937])
    ⟨p2,p5,p30937,True.intro⟩ (by decide +kernel)

theorem p309391 : Nat.Prime 309391 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,3,5,10313])
    ⟨p2,p3,p5,p10313,True.intro⟩ (by decide +kernel)

theorem p309637 : Nat.Prime 309637 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,3,47,61])
    ⟨p2,p2,p3,p3,p3,p47,p61,True.intro⟩ (by decide +kernel)

theorem p309671 : Nat.Prime 309671 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,5,173,179])
    ⟨p2,p5,p173,p179,True.intro⟩ (by decide +kernel)

theorem p310229 : Nat.Prime 310229 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,77557])
    ⟨p2,p2,p77557,True.intro⟩ (by decide +kernel)

theorem p310313 : Nat.Prime 310313 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,79,491])
    ⟨p2,p2,p2,p79,p491,True.intro⟩ (by decide +kernel)

theorem p310501 : Nat.Prime 310501 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,3,5,5,5,23])
    ⟨p2,p2,p3,p3,p3,p5,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p310781 : Nat.Prime 310781 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,41,379])
    ⟨p2,p2,p5,p41,p379,True.intro⟩ (by decide +kernel)

theorem p311551 : Nat.Prime 311551 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,5,31,67])
    ⟨p2,p3,p5,p5,p31,p67,True.intro⟩ (by decide +kernel)

theorem p312007 : Nat.Prime 312007 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,149,349])
    ⟨p2,p3,p149,p349,True.intro⟩ (by decide +kernel)

theorem p312269 : Nat.Prime 312269 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,11,47,151])
    ⟨p2,p2,p11,p47,p151,True.intro⟩ (by decide +kernel)

theorem p312397 : Nat.Prime 312397 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,7,3719])
    ⟨p2,p2,p3,p7,p3719,True.intro⟩ (by decide +kernel)

theorem p313333 : Nat.Prime 313333 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,26111])
    ⟨p2,p2,p3,p26111,True.intro⟩ (by decide +kernel)

theorem p313949 : Nat.Prime 313949 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,78487])
    ⟨p2,p2,p78487,True.intro⟩ (by decide +kernel)

theorem p314219 : Nat.Prime 314219 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,157109])
    ⟨p2,p157109,True.intro⟩ (by decide +kernel)

theorem p314243 : Nat.Prime 314243 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,47,3343])
    ⟨p2,p47,p3343,True.intro⟩ (by decide +kernel)

theorem p314747 : Nat.Prime 314747 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,241,653])
    ⟨p2,p241,p653,True.intro⟩ (by decide +kernel)

theorem p315361 : Nat.Prime 315361 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,3,3,3,5,73])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p73,True.intro⟩ (by decide +kernel)

theorem p315599 : Nat.Prime 315599 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,157799])
    ⟨p2,p157799,True.intro⟩ (by decide +kernel)

theorem p316691 : Nat.Prime 316691 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,11,2879])
    ⟨p2,p5,p11,p2879,True.intro⟩ (by decide +kernel)

theorem p316753 : Nat.Prime 316753 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,6599])
    ⟨p2,p2,p2,p2,p3,p6599,True.intro⟩ (by decide +kernel)

theorem p316793 : Nat.Prime 316793 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,7,5657])
    ⟨p2,p2,p2,p7,p5657,True.intro⟩ (by decide +kernel)

theorem p318173 : Nat.Prime 318173 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,17,4679])
    ⟨p2,p2,p17,p4679,True.intro⟩ (by decide +kernel)

theorem p318191 : Nat.Prime 318191 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,5,47,677])
    ⟨p2,p5,p47,p677,True.intro⟩ (by decide +kernel)

theorem p318919 : Nat.Prime 318919 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,23,2311])
    ⟨p2,p3,p23,p2311,True.intro⟩ (by decide +kernel)

theorem p318979 : Nat.Prime 318979 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,3,3,11,179])
    ⟨p2,p3,p3,p3,p3,p11,p179,True.intro⟩ (by decide +kernel)

theorem p319607 : Nat.Prime 319607 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,37,617])
    ⟨p2,p7,p37,p617,True.intro⟩ (by decide +kernel)

theorem p319829 : Nat.Prime 319829 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,37,2161])
    ⟨p2,p2,p37,p2161,True.intro⟩ (by decide +kernel)

theorem p319897 : Nat.Prime 319897 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,3,3,3,1481])
    ⟨p2,p2,p2,p3,p3,p3,p1481,True.intro⟩ (by decide +kernel)

theorem p319973 : Nat.Prime 319973 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,167,479])
    ⟨p2,p2,p167,p479,True.intro⟩ (by decide +kernel)

theorem p319981 : Nat.Prime 319981 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,2,3,5,5333])
    ⟨p2,p2,p3,p5,p5333,True.intro⟩ (by decide +kernel)

theorem p319993 : Nat.Prime 319993 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,67,199])
    ⟨p2,p2,p2,p3,p67,p199,True.intro⟩ (by decide +kernel)

theorem p320011 : Nat.Prime 320011 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,10667])
    ⟨p2,p3,p5,p10667,True.intro⟩ (by decide +kernel)

theorem p320027 : Nat.Prime 320027 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,22859])
    ⟨p2,p7,p22859,True.intro⟩ (by decide +kernel)

theorem p320083 : Nat.Prime 320083 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,7,7621])
    ⟨p2,p3,p7,p7621,True.intro⟩ (by decide +kernel)

theorem p320143 : Nat.Prime 320143 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,229,233])
    ⟨p2,p3,p229,p233,True.intro⟩ (by decide +kernel)

theorem p320269 : Nat.Prime 320269 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,13,2053])
    ⟨p2,p2,p3,p13,p2053,True.intro⟩ (by decide +kernel)

theorem p320521 : Nat.Prime 320521 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,5,2671])
    ⟨p2,p2,p2,p3,p5,p2671,True.intro⟩ (by decide +kernel)

theorem p321163 : Nat.Prime 321163 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,53527])
    ⟨p2,p3,p53527,True.intro⟩ (by decide +kernel)

theorem p321593 : Nat.Prime 321593 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,61,659])
    ⟨p2,p2,p2,p61,p659,True.intro⟩ (by decide +kernel)

theorem p322919 : Nat.Prime 322919 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,161459])
    ⟨p2,p161459,True.intro⟩ (by decide +kernel)

theorem p322997 : Nat.Prime 322997 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,80749])
    ⟨p2,p2,p80749,True.intro⟩ (by decide +kernel)

theorem p323131 : Nat.Prime 323131 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,10771])
    ⟨p2,p3,p5,p10771,True.intro⟩ (by decide +kernel)

theorem p323207 : Nat.Prime 323207 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,13,31,401])
    ⟨p2,p13,p31,p401,True.intro⟩ (by decide +kernel)

theorem p324529 : Nat.Prime 324529 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,3,6761])
    ⟨p2,p2,p2,p2,p3,p6761,True.intro⟩ (by decide +kernel)

theorem p325063 : Nat.Prime 325063 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,18059])
    ⟨p2,p3,p3,p18059,True.intro⟩ (by decide +kernel)

theorem p325163 : Nat.Prime 325163 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,367,443])
    ⟨p2,p367,p443,True.intro⟩ (by decide +kernel)

theorem p325411 : Nat.Prime 325411 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,5,10847])
    ⟨p2,p3,p5,p10847,True.intro⟩ (by decide +kernel)

theorem p325607 : Nat.Prime 325607 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,71,2293])
    ⟨p2,p71,p2293,True.intro⟩ (by decide +kernel)

theorem p325777 : Nat.Prime 325777 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,11,617])
    ⟨p2,p2,p2,p2,p3,p11,p617,True.intro⟩ (by decide +kernel)

theorem p325889 : Nat.Prime 325889 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,2,2,19,67])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p19,p67,True.intro⟩ (by decide +kernel)

theorem p326159 : Nat.Prime 326159 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,23297])
    ⟨p2,p7,p23297,True.intro⟩ (by decide +kernel)

theorem p326323 : Nat.Prime 326323 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,6043])
    ⟨p2,p3,p3,p3,p6043,True.intro⟩ (by decide +kernel)

theorem p326369 : Nat.Prime 326369 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,7,31,47])
    ⟨p2,p2,p2,p2,p2,p7,p31,p47,True.intro⟩ (by decide +kernel)

theorem p326609 : Nat.Prime 326609 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,137,149])
    ⟨p2,p2,p2,p2,p137,p149,True.intro⟩ (by decide +kernel)

theorem p327001 : Nat.Prime 327001 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,5,5,5,109])
    ⟨p2,p2,p2,p3,p5,p5,p5,p109,True.intro⟩ (by decide +kernel)

theorem p327007 : Nat.Prime 327007 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,37,491])
    ⟨p2,p3,p3,p37,p491,True.intro⟩ (by decide +kernel)

theorem p327251 : Nat.Prime 327251 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,5,5,5,7,11,17])
    ⟨p2,p5,p5,p5,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p327583 : Nat.Prime 327583 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,18199])
    ⟨p2,p3,p3,p18199,True.intro⟩ (by decide +kernel)

theorem p327661 : Nat.Prime 327661 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,5,43,127])
    ⟨p2,p2,p3,p5,p43,p127,True.intro⟩ (by decide +kernel)

theorem p327667 : Nat.Prime 327667 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,97,563])
    ⟨p2,p3,p97,p563,True.intro⟩ (by decide +kernel)

theorem p327799 : Nat.Prime 327799 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,3,18211])
    ⟨p2,p3,p3,p18211,True.intro⟩ (by decide +kernel)

theorem p328213 : Nat.Prime 328213 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,3,3,1013])
    ⟨p2,p2,p3,p3,p3,p3,p1013,True.intro⟩ (by decide +kernel)

theorem p328249 : Nat.Prime 328249 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,3,47,97])
    ⟨p2,p2,p2,p3,p3,p47,p97,True.intro⟩ (by decide +kernel)

theorem p328343 : Nat.Prime 328343 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,47,499])
    ⟨p2,p7,p47,p499,True.intro⟩ (by decide +kernel)

theorem p328379 : Nat.Prime 328379 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,113,1453])
    ⟨p2,p113,p1453,True.intro⟩ (by decide +kernel)

theorem p329027 : Nat.Prime 329027 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,164513])
    ⟨p2,p164513,True.intro⟩ (by decide +kernel)

theorem p329053 : Nat.Prime 329053 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,17,1613])
    ⟨p2,p2,p3,p17,p1613,True.intro⟩ (by decide +kernel)

theorem p329347 : Nat.Prime 329347 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,3,3,3,19,107])
    ⟨p2,p3,p3,p3,p3,p19,p107,True.intro⟩ (by decide +kernel)

theorem p329597 : Nat.Prime 329597 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,17,37,131])
    ⟨p2,p2,p17,p37,p131,True.intro⟩ (by decide +kernel)

theorem p329687 : Nat.Prime 329687 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,23549])
    ⟨p2,p7,p23549,True.intro⟩ (by decide +kernel)

theorem p329711 : Nat.Prime 329711 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,32971])
    ⟨p2,p5,p32971,True.intro⟩ (by decide +kernel)

theorem p329941 : Nat.Prime 329941 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,3,3,3,5,13,47])
    ⟨p2,p2,p3,p3,p3,p5,p13,p47,True.intro⟩ (by decide +kernel)

theorem p330233 : Nat.Prime 330233 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,7,5897])
    ⟨p2,p2,p2,p7,p5897,True.intro⟩ (by decide +kernel)

theorem p330359 : Nat.Prime 330359 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,7,3371])
    ⟨p2,p7,p7,p3371,True.intro⟩ (by decide +kernel)

theorem p330509 : Nat.Prime 330509 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,53,1559])
    ⟨p2,p2,p53,p1559,True.intro⟩ (by decide +kernel)

theorem p330563 : Nat.Prime 330563 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,19,8699])
    ⟨p2,p19,p8699,True.intro⟩ (by decide +kernel)

theorem p331183 : Nat.Prime 331183 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,3,6133])
    ⟨p2,p3,p3,p3,p6133,True.intro⟩ (by decide +kernel)

theorem p331337 : Nat.Prime 331337 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,83,499])
    ⟨p2,p2,p2,p83,p499,True.intro⟩ (by decide +kernel)

theorem p331577 : Nat.Prime 331577 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,7,31,191])
    ⟨p2,p2,p2,p7,p31,p191,True.intro⟩ (by decide +kernel)

theorem p331999 : Nat.Prime 331999 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,55333])
    ⟨p2,p3,p55333,True.intro⟩ (by decide +kernel)

theorem p332441 : Nat.Prime 332441 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,8311])
    ⟨p2,p2,p2,p5,p8311,True.intro⟩ (by decide +kernel)

theorem p333023 : Nat.Prime 333023 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,269,619])
    ⟨p2,p269,p619,True.intro⟩ (by decide +kernel)

theorem p333209 : Nat.Prime 333209 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,41651])
    ⟨p2,p2,p2,p41651,True.intro⟩ (by decide +kernel)

theorem p333341 : Nat.Prime 333341 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,7,2381])
    ⟨p2,p2,p5,p7,p2381,True.intro⟩ (by decide +kernel)

theorem p334637 : Nat.Prime 334637 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,269,311])
    ⟨p2,p2,p269,p311,True.intro⟩ (by decide +kernel)

theorem p334699 : Nat.Prime 334699 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,7,13,613])
    ⟨p2,p3,p7,p13,p613,True.intro⟩ (by decide +kernel)

theorem p334771 : Nat.Prime 334771 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,11159])
    ⟨p2,p3,p5,p11159,True.intro⟩ (by decide +kernel)

theorem p334861 : Nat.Prime 334861 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,2,3,5,5581])
    ⟨p2,p2,p3,p5,p5581,True.intro⟩ (by decide +kernel)

theorem p335641 : Nat.Prime 335641 :=
  prime_packet (g:=14) (width:=20) (qs:=[2,2,2,3,5,2797])
    ⟨p2,p2,p2,p3,p5,p2797,True.intro⟩ (by decide +kernel)

theorem p336157 : Nat.Prime 336157 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,109,257])
    ⟨p2,p2,p3,p109,p257,True.intro⟩ (by decide +kernel)

theorem p336239 : Nat.Prime 336239 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,7,47,73])
    ⟨p2,p7,p7,p47,p73,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
