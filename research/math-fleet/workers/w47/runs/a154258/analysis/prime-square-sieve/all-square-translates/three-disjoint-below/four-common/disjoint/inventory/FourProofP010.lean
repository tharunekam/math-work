import FourSetWitness
import FourProofP000
import FourProofP001
import FourProofP004
import FourProofP008
import FourProofP005
import FourProofP002
import FourProofP007
import FourProofP003
import FourProofP009
import FourProofP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p110647 : Nat.Prime 110647 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,683])
    ⟨p2,p3,p3,p3,p3,p683,True.intro⟩ (by decide +kernel)

theorem p113383 : Nat.Prime 113383 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,6299])
    ⟨p2,p3,p3,p6299,True.intro⟩ (by decide +kernel)

theorem p113567 : Nat.Prime 113567 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,56783])
    ⟨p2,p56783,True.intro⟩ (by decide +kernel)

theorem p115601 : Nat.Prime 115601 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,5,5,17,17])
    ⟨p2,p2,p2,p2,p5,p5,p17,p17,True.intro⟩ (by decide +kernel)

theorem p115769 : Nat.Prime 115769 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,29,499])
    ⟨p2,p2,p2,p29,p499,True.intro⟩ (by decide +kernel)

theorem p115901 : Nat.Prime 115901 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,19,61])
    ⟨p2,p2,p5,p5,p19,p61,True.intro⟩ (by decide +kernel)

theorem p116141 : Nat.Prime 116141 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5807])
    ⟨p2,p2,p5,p5807,True.intro⟩ (by decide +kernel)

theorem p116177 : Nat.Prime 116177 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,53,137])
    ⟨p2,p2,p2,p2,p53,p137,True.intro⟩ (by decide +kernel)

theorem p118687 : Nat.Prime 118687 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,131,151])
    ⟨p2,p3,p131,p151,True.intro⟩ (by decide +kernel)

theorem p120401 : Nat.Prime 120401 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,5,7,43])
    ⟨p2,p2,p2,p2,p5,p5,p7,p43,True.intro⟩ (by decide +kernel)

theorem p120539 : Nat.Prime 120539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,5479])
    ⟨p2,p11,p5479,True.intro⟩ (by decide +kernel)

theorem p121787 : Nat.Prime 121787 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,8699])
    ⟨p2,p7,p8699,True.intro⟩ (by decide +kernel)

theorem p122099 : Nat.Prime 122099 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,41,1489])
    ⟨p2,p41,p1489,True.intro⟩ (by decide +kernel)

theorem p122651 : Nat.Prime 122651 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,11,223])
    ⟨p2,p5,p5,p11,p223,True.intro⟩ (by decide +kernel)

theorem p124247 : Nat.Prime 124247 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,23,37,73])
    ⟨p2,p23,p37,p73,True.intro⟩ (by decide +kernel)

theorem p124493 : Nat.Prime 124493 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,31123])
    ⟨p2,p2,p31123,True.intro⟩ (by decide +kernel)

theorem p124601 : Nat.Prime 124601 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,5,7,89])
    ⟨p2,p2,p2,p5,p5,p7,p89,True.intro⟩ (by decide +kernel)

theorem p125669 : Nat.Prime 125669 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,89,353])
    ⟨p2,p2,p89,p353,True.intro⟩ (by decide +kernel)

theorem p126613 : Nat.Prime 126613 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3517])
    ⟨p2,p2,p3,p3,p3517,True.intro⟩ (by decide +kernel)

theorem p128201 : Nat.Prime 128201 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,5,641])
    ⟨p2,p2,p2,p5,p5,p641,True.intro⟩ (by decide +kernel)

theorem p128761 : Nat.Prime 128761 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,2,2,3,5,29,37])
    ⟨p2,p2,p2,p3,p5,p29,p37,True.intro⟩ (by decide +kernel)

theorem p128873 : Nat.Prime 128873 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,89,181])
    ⟨p2,p2,p2,p89,p181,True.intro⟩ (by decide +kernel)

theorem p128879 : Nat.Prime 128879 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,64439])
    ⟨p2,p64439,True.intro⟩ (by decide +kernel)

theorem p129509 : Nat.Prime 129509 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,32377])
    ⟨p2,p2,p32377,True.intro⟩ (by decide +kernel)

theorem p130787 : Nat.Prime 130787 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,65393])
    ⟨p2,p65393,True.intro⟩ (by decide +kernel)

theorem p131267 : Nat.Prime 131267 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,65633])
    ⟨p2,p65633,True.intro⟩ (by decide +kernel)

theorem p133451 : Nat.Prime 133451 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,5,5,17,157])
    ⟨p2,p5,p5,p17,p157,True.intro⟩ (by decide +kernel)

theorem p134683 : Nat.Prime 134683 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,22447])
    ⟨p2,p3,p22447,True.intro⟩ (by decide +kernel)

theorem p135461 : Nat.Prime 135461 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,13,521])
    ⟨p2,p2,p5,p13,p521,True.intro⟩ (by decide +kernel)

theorem p135607 : Nat.Prime 135607 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,97,233])
    ⟨p2,p3,p97,p233,True.intro⟩ (by decide +kernel)

theorem p136303 : Nat.Prime 136303 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,22717])
    ⟨p2,p3,p22717,True.intro⟩ (by decide +kernel)

theorem p136333 : Nat.Prime 136333 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,7,541])
    ⟨p2,p2,p3,p3,p7,p541,True.intro⟩ (by decide +kernel)

theorem p136711 : Nat.Prime 136711 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,3,3,5,7,7,31])
    ⟨p2,p3,p3,p5,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p138311 : Nat.Prime 138311 :=
  prime_packet (g:=23) (width:=19) (qs:=[2,5,13831])
    ⟨p2,p5,p13831,True.intro⟩ (by decide +kernel)

theorem p139123 : Nat.Prime 139123 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,59,131])
    ⟨p2,p3,p3,p59,p131,True.intro⟩ (by decide +kernel)

theorem p143617 : Nat.Prime 143617 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,2,2,2,3,11,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p11,p17,True.intro⟩ (by decide +kernel)

theorem p144779 : Nat.Prime 144779 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,191,379])
    ⟨p2,p191,p379,True.intro⟩ (by decide +kernel)

theorem p146683 : Nat.Prime 146683 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,29,281])
    ⟨p2,p3,p3,p29,p281,True.intro⟩ (by decide +kernel)

theorem p146917 : Nat.Prime 146917 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,7,11,53])
    ⟨p2,p2,p3,p3,p7,p11,p53,True.intro⟩ (by decide +kernel)

theorem p148763 : Nat.Prime 148763 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,74381])
    ⟨p2,p74381,True.intro⟩ (by decide +kernel)

theorem p151289 : Nat.Prime 151289 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,18911])
    ⟨p2,p2,p2,p18911,True.intro⟩ (by decide +kernel)

theorem p151969 : Nat.Prime 151969 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,2,3,1583])
    ⟨p2,p2,p2,p2,p2,p3,p1583,True.intro⟩ (by decide +kernel)

theorem p154727 : Nat.Prime 154727 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,13,541])
    ⟨p2,p11,p13,p541,True.intro⟩ (by decide +kernel)

theorem p157543 : Nat.Prime 157543 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,11,11,31])
    ⟨p2,p3,p7,p11,p11,p31,True.intro⟩ (by decide +kernel)

theorem p157823 : Nat.Prime 157823 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,11273])
    ⟨p2,p7,p11273,True.intro⟩ (by decide +kernel)

theorem p158443 : Nat.Prime 158443 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,26407])
    ⟨p2,p3,p26407,True.intro⟩ (by decide +kernel)

theorem p160739 : Nat.Prime 160739 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,80369])
    ⟨p2,p80369,True.intro⟩ (by decide +kernel)

theorem p161221 : Nat.Prime 161221 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,2687])
    ⟨p2,p2,p3,p5,p2687,True.intro⟩ (by decide +kernel)

theorem p161527 : Nat.Prime 161527 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,26921])
    ⟨p2,p3,p26921,True.intro⟩ (by decide +kernel)

theorem p161879 : Nat.Prime 161879 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,29,2791])
    ⟨p2,p29,p2791,True.intro⟩ (by decide +kernel)

theorem p161923 : Nat.Prime 161923 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,26987])
    ⟨p2,p3,p26987,True.intro⟩ (by decide +kernel)

theorem p163243 : Nat.Prime 163243 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,3023])
    ⟨p2,p3,p3,p3,p3023,True.intro⟩ (by decide +kernel)

theorem p164831 : Nat.Prime 164831 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,53,311])
    ⟨p2,p5,p53,p311,True.intro⟩ (by decide +kernel)

theorem p165173 : Nat.Prime 165173 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,17,347])
    ⟨p2,p2,p7,p17,p347,True.intro⟩ (by decide +kernel)

theorem p165343 : Nat.Prime 165343 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,17,1621])
    ⟨p2,p3,p17,p1621,True.intro⟩ (by decide +kernel)

theorem p165443 : Nat.Prime 165443 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,82721])
    ⟨p2,p82721,True.intro⟩ (by decide +kernel)

theorem p167267 : Nat.Prime 167267 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,7603])
    ⟨p2,p11,p7603,True.intro⟩ (by decide +kernel)

theorem p167899 : Nat.Prime 167899 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,27983])
    ⟨p2,p3,p27983,True.intro⟩ (by decide +kernel)

theorem p168631 : Nat.Prime 168631 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,5,7,11,73])
    ⟨p2,p3,p5,p7,p11,p73,True.intro⟩ (by decide +kernel)

theorem p169489 : Nat.Prime 169489 :=
  prime_packet (g:=14) (width:=19) (qs:=[2,2,2,2,3,3,11,107])
    ⟨p2,p2,p2,p2,p3,p3,p11,p107,True.intro⟩ (by decide +kernel)

theorem p170263 : Nat.Prime 170263 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,3,1051])
    ⟨p2,p3,p3,p3,p3,p1051,True.intro⟩ (by decide +kernel)

theorem p171253 : Nat.Prime 171253 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,67,71])
    ⟨p2,p2,p3,p3,p67,p71,True.intro⟩ (by decide +kernel)

theorem p172127 : Nat.Prime 172127 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,89,967])
    ⟨p2,p89,p967,True.intro⟩ (by decide +kernel)

theorem p172283 : Nat.Prime 172283 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,41,191])
    ⟨p2,p11,p41,p191,True.intro⟩ (by decide +kernel)

theorem p172331 : Nat.Prime 172331 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,19,907])
    ⟨p2,p5,p19,p907,True.intro⟩ (by decide +kernel)

theorem p173359 : Nat.Prime 173359 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,9631])
    ⟨p2,p3,p3,p9631,True.intro⟩ (by decide +kernel)

theorem p175079 : Nat.Prime 175079 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,87539])
    ⟨p2,p87539,True.intro⟩ (by decide +kernel)

theorem p175499 : Nat.Prime 175499 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,47,1867])
    ⟨p2,p47,p1867,True.intro⟩ (by decide +kernel)

theorem p177239 : Nat.Prime 177239 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,23,3853])
    ⟨p2,p23,p3853,True.intro⟩ (by decide +kernel)

theorem p177409 : Nat.Prime 177409 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,2,2,2,2,2,2,3,3,7,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p180533 : Nat.Prime 180533 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,11,11,373])
    ⟨p2,p2,p11,p11,p373,True.intro⟩ (by decide +kernel)

theorem p181273 : Nat.Prime 181273 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,7,13,83])
    ⟨p2,p2,p2,p3,p7,p13,p83,True.intro⟩ (by decide +kernel)

theorem p185543 : Nat.Prime 185543 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,29,457])
    ⟨p2,p7,p29,p457,True.intro⟩ (by decide +kernel)

theorem p185599 : Nat.Prime 185599 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,7,491])
    ⟨p2,p3,p3,p3,p7,p491,True.intro⟩ (by decide +kernel)

theorem p185753 : Nat.Prime 185753 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,31,107])
    ⟨p2,p2,p2,p7,p31,p107,True.intro⟩ (by decide +kernel)

theorem p187433 : Nat.Prime 187433 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,3347])
    ⟨p2,p2,p2,p7,p3347,True.intro⟩ (by decide +kernel)

theorem p189307 : Nat.Prime 189307 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,13,809])
    ⟨p2,p3,p3,p13,p809,True.intro⟩ (by decide +kernel)

theorem p189391 : Nat.Prime 189391 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,5,59,107])
    ⟨p2,p3,p5,p59,p107,True.intro⟩ (by decide +kernel)

theorem p192697 : Nat.Prime 192697 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,7,31,37])
    ⟨p2,p2,p2,p3,p7,p31,p37,True.intro⟩ (by decide +kernel)

theorem p192923 : Nat.Prime 192923 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,96461])
    ⟨p2,p96461,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
