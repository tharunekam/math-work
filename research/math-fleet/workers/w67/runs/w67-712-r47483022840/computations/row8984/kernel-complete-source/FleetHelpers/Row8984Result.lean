import FleetHelpers.Row8984Cell00
import FleetHelpers.Row8984Cell01
import FleetHelpers.Row8984Cell02
import FleetHelpers.Row8984Cell03
import FleetHelpers.Row8984Cell04
import FleetHelpers.Row8984Cell05
import FleetHelpers.Row8984Cell06
import FleetHelpers.Row8984Cell07
import FleetHelpers.Row8984Cell08
import FleetHelpers.Row8984Cell09
import FleetHelpers.Row8984Cell10
import FleetHelpers.Row8984Cell11
import FleetHelpers.Row8984Cell12
import FleetHelpers.Row8984Cell13
import FleetHelpers.Row8984Cell14
import FleetHelpers.Row8984Cell15
import FleetHelpers.Row8984Cell16
import FleetHelpers.Row8984Cell17
import FleetHelpers.Row8984Cell18
import FleetHelpers.Row8984Cell19
import FleetHelpers.Row8984Cell20
import FleetHelpers.Row8984Cell21
import FleetHelpers.Row8984Cell22
import FleetHelpers.Row8984Cell23
import FleetHelpers.Row8984Cell24
import FleetHelpers.Row8984Cell25
import FleetHelpers.Row8984Cell26
import FleetHelpers.Row8984Cell27
import FleetHelpers.Row8984Cell28
import FleetHelpers.Row8984Cell29
import FleetHelpers.Row8984Cell30
import FleetHelpers.Row8984Cell31
import FleetHelpers.Row8984Cell32
import FleetHelpers.Row8984Cell33
import FleetHelpers.Row8984Cell34
import FleetHelpers.Row8984Cell35
import FleetHelpers.Row8984Cell36
import FleetHelpers.Row8984Cell37
import FleetHelpers.Row8984Cell38
import FleetHelpers.Row8984Cell39
import FleetHelpers.Row8984Cell40
import FleetHelpers.Row8984Cell41
import FleetHelpers.Row8984Cell42
import FleetHelpers.Row8984Cell43
import FleetHelpers.Row8984Cell44
import FleetHelpers.Row8984Cell45
import FleetHelpers.Row8984Cell46
import FleetHelpers.Row8984Cell47
import FleetHelpers.Row8984Cell48
import FleetHelpers.Row8984Cell49
import FleetHelpers.Row8984Cell50
import FleetHelpers.Row8984Cell51
import FleetHelpers.Row8984Cell52
import FleetHelpers.Row8984Cell53
import FleetHelpers.Row8984Cell54
import FleetHelpers.Row8984Cell55
import FleetHelpers.Row8984Cell56
import FleetHelpers.Row8984Cell57
import FleetHelpers.Row8984Cell58
import FleetHelpers.Row8984Cell59
import FleetHelpers.Row8984Cell60
import FleetHelpers.Row8984Cell61
import FleetHelpers.Row8984Cell62
import FleetHelpers.Row8984Cell63
import FleetHelpers.Row8984Cell64
import FleetHelpers.Row8984Cell65
import FleetHelpers.Row8984Geometry

namespace FleetHelpers.Row8984
open scoped BigOperators
open SixAlcoved
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem ok00 : Good (rankRays ⟨1,2,5,4,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,2,5,4,3⟩ a i = Cell00.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,2,5,4,3⟩ = Cell00.ray0 from funext fun a => funext (eqv a)]
  exact Cell00.good0

private theorem ok01 : Good (rankRays ⟨1,3,2,5,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,3,2,5,4⟩ a i = Cell01.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,3,2,5,4⟩ = Cell01.ray0 from funext fun a => funext (eqv a)]
  exact Cell01.good0

private theorem ok02 : Good (rankRays ⟨1,3,5,4,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,3,5,4,2⟩ a i = Cell02.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,3,5,4,2⟩ = Cell02.ray0 from funext fun a => funext (eqv a)]
  exact Cell02.good0

private theorem ok03 : Good (rankRays ⟨1,4,2,5,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,4,2,5,3⟩ a i = Cell03.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,4,2,5,3⟩ = Cell03.ray0 from funext fun a => funext (eqv a)]
  exact Cell03.good0

private theorem ok04 : Good (rankRays ⟨1,4,3,2,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,4,3,2,5⟩ a i = Cell04.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,4,3,2,5⟩ = Cell04.ray0 from funext fun a => funext (eqv a)]
  exact Cell04.good0

private theorem ok05 : Good (rankRays ⟨1,4,3,5,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,4,3,5,2⟩ a i = Cell05.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,4,3,5,2⟩ = Cell05.ray0 from funext fun a => funext (eqv a)]
  exact Cell05.good0

private theorem ok06 : Good (rankRays ⟨1,4,5,3,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,4,5,3,2⟩ a i = Cell06.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,4,5,3,2⟩ = Cell06.ray0 from funext fun a => funext (eqv a)]
  exact Cell06.good0

private theorem ok07 : Good (rankRays ⟨1,5,2,4,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,5,2,4,3⟩ a i = Cell07.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,5,2,4,3⟩ = Cell07.ray0 from funext fun a => funext (eqv a)]
  exact Cell07.good0

private theorem ok08 : Good (rankRays ⟨1,5,3,2,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,5,3,2,4⟩ a i = Cell08.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,5,3,2,4⟩ = Cell08.ray0 from funext fun a => funext (eqv a)]
  exact Cell08.good0

private theorem ok09 : Good (rankRays ⟨1,5,3,4,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,5,3,4,2⟩ a i = Cell09.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,5,3,4,2⟩ = Cell09.ray0 from funext fun a => funext (eqv a)]
  exact Cell09.good0

private theorem ok10 : Good (rankRays ⟨1,5,4,2,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨1,5,4,2,3⟩ a i = Cell10.ray0 a i := by decide +kernel
  rw [show rankRays ⟨1,5,4,2,3⟩ = Cell10.ray0 from funext fun a => funext (eqv a)]
  exact Cell10.good0

private theorem ok11 : Good (rankRays ⟨2,1,3,5,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,1,3,5,4⟩ a i = Cell11.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,1,3,5,4⟩ = Cell11.ray0 from funext fun a => funext (eqv a)]
  exact Cell11.good0

private theorem ok12 : Good (rankRays ⟨2,1,4,3,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,1,4,3,5⟩ a i = Cell12.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,1,4,3,5⟩ = Cell12.ray0 from funext fun a => funext (eqv a)]
  exact Cell12.good0

private theorem ok13 : Good (rankRays ⟨2,1,4,5,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,1,4,5,3⟩ a i = Cell13.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,1,4,5,3⟩ = Cell13.ray0 from funext fun a => funext (eqv a)]
  exact Cell13.good0

private theorem ok14 : Good (rankRays ⟨2,1,5,3,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,1,5,3,4⟩ a i = Cell14.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,1,5,3,4⟩ = Cell14.ray0 from funext fun a => funext (eqv a)]
  exact Cell14.good0

private theorem ok15 : Good (rankRays ⟨2,3,1,5,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,3,1,5,4⟩ a i = Cell15.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,3,1,5,4⟩ = Cell15.ray0 from funext fun a => funext (eqv a)]
  exact Cell15.good0

private theorem ok16 : Good (rankRays ⟨2,3,5,4,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,3,5,4,1⟩ a i = Cell16.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,3,5,4,1⟩ = Cell16.ray0 from funext fun a => funext (eqv a)]
  exact Cell16.good0

private theorem ok17 : Good (rankRays ⟨2,4,1,5,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,4,1,5,3⟩ a i = Cell17.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,4,1,5,3⟩ = Cell17.ray0 from funext fun a => funext (eqv a)]
  exact Cell17.good0

private theorem ok18 : Good (rankRays ⟨2,4,3,1,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,4,3,1,5⟩ a i = Cell18.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,4,3,1,5⟩ = Cell18.ray0 from funext fun a => funext (eqv a)]
  exact Cell18.good0

private theorem ok19 : Good (rankRays ⟨2,4,3,5,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,4,3,5,1⟩ a i = Cell19.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,4,3,5,1⟩ = Cell19.ray0 from funext fun a => funext (eqv a)]
  exact Cell19.good0

private theorem ok20 : Good (rankRays ⟨2,4,5,3,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,4,5,3,1⟩ a i = Cell20.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,4,5,3,1⟩ = Cell20.ray0 from funext fun a => funext (eqv a)]
  exact Cell20.good0

private theorem ok21 : Good (rankRays ⟨2,5,1,4,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,5,1,4,3⟩ a i = Cell21.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,5,1,4,3⟩ = Cell21.ray0 from funext fun a => funext (eqv a)]
  exact Cell21.good0

private theorem ok22 : Good (rankRays ⟨2,5,3,1,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,5,3,1,4⟩ a i = Cell22.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,5,3,1,4⟩ = Cell22.ray0 from funext fun a => funext (eqv a)]
  exact Cell22.good0

private theorem ok23 : Good (rankRays ⟨2,5,3,4,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,5,3,4,1⟩ a i = Cell23.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,5,3,4,1⟩ = Cell23.ray0 from funext fun a => funext (eqv a)]
  exact Cell23.good0

private theorem ok24 : Good (rankRays ⟨2,5,4,1,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨2,5,4,1,3⟩ a i = Cell24.ray0 a i := by decide +kernel
  rw [show rankRays ⟨2,5,4,1,3⟩ = Cell24.ray0 from funext fun a => funext (eqv a)]
  exact Cell24.good0

private theorem ok25 : Good (rankRays ⟨3,1,2,5,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,1,2,5,4⟩ a i = Cell25.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,1,2,5,4⟩ = Cell25.ray0 from funext fun a => funext (eqv a)]
  exact Cell25.good0

private theorem ok26 : Good (rankRays ⟨3,1,4,2,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,1,4,2,5⟩ a i = Cell26.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,1,4,2,5⟩ = Cell26.ray0 from funext fun a => funext (eqv a)]
  exact Cell26.good0

private theorem ok27 : Good (rankRays ⟨3,1,4,5,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,1,4,5,2⟩ a i = Cell27.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,1,4,5,2⟩ = Cell27.ray0 from funext fun a => funext (eqv a)]
  exact Cell27.good0

private theorem ok28 : Good (rankRays ⟨3,1,5,2,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,1,5,2,4⟩ a i = Cell28.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,1,5,2,4⟩ = Cell28.ray0 from funext fun a => funext (eqv a)]
  exact Cell28.good0

private theorem ok29 : Good (rankRays ⟨3,2,1,4,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,2,1,4,5⟩ a i = Cell29.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,2,1,4,5⟩ = Cell29.ray0 from funext fun a => funext (eqv a)]
  exact Cell29.good0

private theorem ok30 : Good (rankRays ⟨3,2,4,1,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,2,4,1,5⟩ a i = Cell30.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,2,4,1,5⟩ = Cell30.ray0 from funext fun a => funext (eqv a)]
  exact Cell30.good0

private theorem ok31 : Good (rankRays ⟨3,2,4,5,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,2,4,5,1⟩ a i = Cell31.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,2,4,5,1⟩ = Cell31.ray0 from funext fun a => funext (eqv a)]
  exact Cell31.good0

private theorem ok32 : Good (rankRays ⟨3,2,5,1,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,2,5,1,4⟩ a i = Cell32.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,2,5,1,4⟩ = Cell32.ray0 from funext fun a => funext (eqv a)]
  exact Cell32.good0

private theorem ok33 : Good (rankRays ⟨3,4,1,5,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,4,1,5,2⟩ a i = Cell33.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,4,1,5,2⟩ = Cell33.ray0 from funext fun a => funext (eqv a)]
  exact Cell33.good0

private theorem ok34 : Good (rankRays ⟨3,4,2,1,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,4,2,1,5⟩ a i = Cell34.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,4,2,1,5⟩ = Cell34.ray0 from funext fun a => funext (eqv a)]
  exact Cell34.good0

private theorem ok35 : Good (rankRays ⟨3,4,2,5,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,4,2,5,1⟩ a i = Cell35.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,4,2,5,1⟩ = Cell35.ray0 from funext fun a => funext (eqv a)]
  exact Cell35.good0

private theorem ok36 : Good (rankRays ⟨3,4,5,2,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,4,5,2,1⟩ a i = Cell36.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,4,5,2,1⟩ = Cell36.ray0 from funext fun a => funext (eqv a)]
  exact Cell36.good0

private theorem ok37 : Good (rankRays ⟨3,5,1,4,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,5,1,4,2⟩ a i = Cell37.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,5,1,4,2⟩ = Cell37.ray0 from funext fun a => funext (eqv a)]
  exact Cell37.good0

private theorem ok38 : Good (rankRays ⟨3,5,2,1,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,5,2,1,4⟩ a i = Cell38.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,5,2,1,4⟩ = Cell38.ray0 from funext fun a => funext (eqv a)]
  exact Cell38.good0

private theorem ok39 : Good (rankRays ⟨3,5,2,4,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,5,2,4,1⟩ a i = Cell39.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,5,2,4,1⟩ = Cell39.ray0 from funext fun a => funext (eqv a)]
  exact Cell39.good0

private theorem ok40 : Good (rankRays ⟨3,5,4,1,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨3,5,4,1,2⟩ a i = Cell40.ray0 a i := by decide +kernel
  rw [show rankRays ⟨3,5,4,1,2⟩ = Cell40.ray0 from funext fun a => funext (eqv a)]
  exact Cell40.good0

private theorem ok41 : Good (rankRays ⟨4,1,2,5,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,1,2,5,3⟩ a i = Cell41.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,1,2,5,3⟩ = Cell41.ray0 from funext fun a => funext (eqv a)]
  exact Cell41.good0

private theorem ok42 : Good (rankRays ⟨4,1,3,2,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,1,3,2,5⟩ a i = Cell42.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,1,3,2,5⟩ = Cell42.ray0 from funext fun a => funext (eqv a)]
  exact Cell42.good0

private theorem ok43 : Good (rankRays ⟨4,1,3,5,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,1,3,5,2⟩ a i = Cell43.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,1,3,5,2⟩ = Cell43.ray0 from funext fun a => funext (eqv a)]
  exact Cell43.good0

private theorem ok44 : Good (rankRays ⟨4,1,5,2,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,1,5,2,3⟩ a i = Cell44.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,1,5,2,3⟩ = Cell44.ray0 from funext fun a => funext (eqv a)]
  exact Cell44.good0

private theorem ok45 : Good (rankRays ⟨4,2,1,3,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,2,1,3,5⟩ a i = Cell45.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,2,1,3,5⟩ = Cell45.ray0 from funext fun a => funext (eqv a)]
  exact Cell45.good0

private theorem ok46 : Good (rankRays ⟨4,2,3,1,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,2,3,1,5⟩ a i = Cell46.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,2,3,1,5⟩ = Cell46.ray0 from funext fun a => funext (eqv a)]
  exact Cell46.good0

private theorem ok47 : Good (rankRays ⟨4,2,3,5,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,2,3,5,1⟩ a i = Cell47.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,2,3,5,1⟩ = Cell47.ray0 from funext fun a => funext (eqv a)]
  exact Cell47.good0

private theorem ok48 : Good (rankRays ⟨4,2,5,1,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,2,5,1,3⟩ a i = Cell48.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,2,5,1,3⟩ = Cell48.ray0 from funext fun a => funext (eqv a)]
  exact Cell48.good0

private theorem ok49 : Good (rankRays ⟨4,3,1,2,5⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,3,1,2,5⟩ a i = Cell49.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,3,1,2,5⟩ = Cell49.ray0 from funext fun a => funext (eqv a)]
  exact Cell49.good0

private theorem ok50 : Good (rankRays ⟨4,3,5,1,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,3,5,1,2⟩ a i = Cell50.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,3,5,1,2⟩ = Cell50.ray0 from funext fun a => funext (eqv a)]
  exact Cell50.good0

private theorem ok51 : Good (rankRays ⟨4,5,1,3,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,5,1,3,2⟩ a i = Cell51.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,5,1,3,2⟩ = Cell51.ray0 from funext fun a => funext (eqv a)]
  exact Cell51.good0

private theorem ok52 : Good (rankRays ⟨4,5,2,1,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,5,2,1,3⟩ a i = Cell52.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,5,2,1,3⟩ = Cell52.ray0 from funext fun a => funext (eqv a)]
  exact Cell52.good0

private theorem ok53 : Good (rankRays ⟨4,5,2,3,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,5,2,3,1⟩ a i = Cell53.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,5,2,3,1⟩ = Cell53.ray0 from funext fun a => funext (eqv a)]
  exact Cell53.good0

private theorem ok54 : Good (rankRays ⟨4,5,3,1,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨4,5,3,1,2⟩ a i = Cell54.ray0 a i := by decide +kernel
  rw [show rankRays ⟨4,5,3,1,2⟩ = Cell54.ray0 from funext fun a => funext (eqv a)]
  exact Cell54.good0

private theorem ok55 : Good (rankRays ⟨5,1,2,4,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,1,2,4,3⟩ a i = Cell55.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,1,2,4,3⟩ = Cell55.ray0 from funext fun a => funext (eqv a)]
  exact Cell55.good0

private theorem ok56 : Good (rankRays ⟨5,1,3,2,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,1,3,2,4⟩ a i = Cell56.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,1,3,2,4⟩ = Cell56.ray0 from funext fun a => funext (eqv a)]
  exact Cell56.good0

private theorem ok57 : Good (rankRays ⟨5,1,3,4,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,1,3,4,2⟩ a i = Cell57.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,1,3,4,2⟩ = Cell57.ray0 from funext fun a => funext (eqv a)]
  exact Cell57.good0

private theorem ok58 : Good (rankRays ⟨5,1,4,2,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,1,4,2,3⟩ a i = Cell58.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,1,4,2,3⟩ = Cell58.ray0 from funext fun a => funext (eqv a)]
  exact Cell58.good0

private theorem ok59 : Good (rankRays ⟨5,2,1,3,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,2,1,3,4⟩ a i = Cell59.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,2,1,3,4⟩ = Cell59.ray0 from funext fun a => funext (eqv a)]
  exact Cell59.good0

private theorem ok60 : Good (rankRays ⟨5,2,3,1,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,2,3,1,4⟩ a i = Cell60.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,2,3,1,4⟩ = Cell60.ray0 from funext fun a => funext (eqv a)]
  exact Cell60.good0

private theorem ok61 : Good (rankRays ⟨5,2,3,4,1⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,2,3,4,1⟩ a i = Cell61.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,2,3,4,1⟩ = Cell61.ray0 from funext fun a => funext (eqv a)]
  exact Cell61.good0

private theorem ok62 : Good (rankRays ⟨5,2,4,1,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,2,4,1,3⟩ a i = Cell62.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,2,4,1,3⟩ = Cell62.ray0 from funext fun a => funext (eqv a)]
  exact Cell62.good0

private theorem ok63 : Good (rankRays ⟨5,3,1,2,4⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,3,1,2,4⟩ a i = Cell63.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,3,1,2,4⟩ = Cell63.ray0 from funext fun a => funext (eqv a)]
  exact Cell63.good0

private theorem ok64 : Good (rankRays ⟨5,3,4,1,2⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,3,4,1,2⟩ a i = Cell64.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,3,4,1,2⟩ = Cell64.ray0 from funext fun a => funext (eqv a)]
  exact Cell64.good0

private theorem ok65 : Good (rankRays ⟨5,4,1,2,3⟩) := by
  have eqv : ∀ a i : I, rankRays ⟨5,4,1,2,3⟩ a i = Cell65.ray0 a i := by decide +kernel
  rw [show rankRays ⟨5,4,1,2,3⟩ = Cell65.ray0 from funext fun a => funext (eqv a)]
  exact Cell65.good0

theorem all_chambers : ∀ p ∈ catalog, Good (rankRays p) := by
  simp only [catalog,List.forall_mem_cons]
  exact ⟨ok00,ok01,ok02,ok03,ok04,ok05,ok06,ok07,ok08,ok09,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,fun _ h => by cases h⟩

theorem stationary_upper (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ 1/3)
    (mass : ∑ i, x i = 1)
    (stationary : ∀ t, StationaryForms.slice tensor x t = CubicForms.score tensor x) :
    CubicForms.score tensor x ≤ 5/9 := on_diffuse_simplex all_chambers x nn cap mass stationary
end FleetHelpers.Row8984
