import AllSquareTriples

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TriplePilot
open A154258.AdjacentEight

theorem p2 : Nat.Prime 2 := by decide +kernel

theorem p3 : Nat.Prime 3 := by decide +kernel

theorem p5 : Nat.Prime 5 := by decide +kernel

theorem p11 : Nat.Prime 11 := by decide +kernel

theorem p13 : Nat.Prime 13 := by decide +kernel

theorem p17 : Nat.Prime 17 := by decide +kernel

theorem p19 : Nat.Prime 19 := by decide +kernel

theorem p37 : Nat.Prime 37 := by decide +kernel

theorem p61 : Nat.Prime 61 := by decide +kernel

theorem p317 : Nat.Prime 317 := by decide +kernel

theorem p547 : Nat.Prime 547 := by decide +kernel

theorem p569 : Nat.Prime 569 := by decide +kernel

theorem p733 : Nat.Prime 733 := by decide +kernel

theorem p1091 : Nat.Prime 1091 := by decide +kernel

theorem p3307 : Nat.Prime 3307 := by decide +kernel

theorem p24923 : Nat.Prime 24923 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,17,733])
    ⟨p2,p17,p733,True.intro⟩ (by decide +kernel)

theorem p1264897 : Nat.Prime 1264897 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,2,2,2,2,3,3,3,3,61])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p61,True.intro⟩ (by decide +kernel)

theorem p4376076581 : Nat.Prime 4376076581 :=
  prime_packet (g:=3) (width:=34) (qs:=[2,2,5,19,37,547,569])
    ⟨p2,p2,p5,p19,p37,p547,p569,True.intro⟩ (by decide +kernel)

theorem p26256459487 : Nat.Prime 26256459487 :=
  prime_packet (g:=3) (width:=36) (qs:=[2,3,4376076581])
    ⟨p2,p3,p4376076581,True.intro⟩ (by decide +kernel)

theorem p50196172549 : Nat.Prime 50196172549 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,3307,1264897])
    ⟨p2,p2,p3,p3307,p1264897,True.intro⟩ (by decide +kernel)

theorem p10240019199829 : Nat.Prime 10240019199829 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,3,11,317,1091,24923])
    ⟨p2,p2,p3,p3,p3,p11,p317,p1091,p24923,True.intro⟩ (by decide +kernel)

theorem p10240019199931 : Nat.Prime 10240019199931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,13,26256459487])
    ⟨p2,p3,p5,p13,p26256459487,True.intro⟩ (by decide +kernel)

theorem p10240019199997 : Nat.Prime 10240019199997 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,17,50196172549])
    ⟨p2,p2,p3,p17,p50196172549,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TriplePilot
