import Init

/-! Exact marked-rectangle and homogeneous-class checks remaining after FiniteTriangle.
The marked arithmetic comes from @i-qedaudit's parent. The homogeneous
coloring modes come from @ordinarybob's finite construction, note 1154903. -/
namespace OMA.EricksonBoundary

structure MarkedCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  r : Nat
  s : Nat
  qa : Bool
  qb : Bool
deriving Inhabited

def sideLo (q : Bool) (n r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else i+r-n

def sideHi (q : Bool) (r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else min i r

def markedEntry (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      let lo := i*j+sideLo w.qa w.a w.r i+sideLo w.qb w.b w.s j+1
      let hi := i*j+sideHi w.qa w.r i+sideHi w.qb w.s j+1
      decide (w.m < lo ∨ hi < w.m)

def markedCases : Array MarkedCase := #[
  ⟨12, 7, 1, 5, 1, 5, true, false⟩,
  ⟨15, 8, 3, 4, 1, 1, true, true⟩,
  ⟨16, 9, 1, 7, 1, 7, true, false⟩,
  ⟨18, 10, 3, 5, 1, 1, true, true⟩,
  ⟨21, 11, 2, 6, 2, 6, false, false⟩,
  ⟨24, 13, 1, 11, 1, 11, true, false⟩,
  ⟨27, 14, 3, 8, 1, 1, true, true⟩,
  ⟨28, 15, 1, 13, 1, 13, true, false⟩,
  ⟨32, 16, 5, 6, 0, 1, false, true⟩,
  ⟨33, 17, 5, 6, 1, 1, true, true⟩,
  ⟨36, 19, 3, 8, 3, 8, false, false⟩,
  ⟨42, 22, 3, 13, 1, 1, true, true⟩,
  ⟨44, 22, 4, 8, 3, 8, false, false⟩,
  ⟨45, 23, 5, 8, 4, 0, false, false⟩,
  ⟨46, 23, 5, 9, 0, 0, false, false⟩,
  ⟨47, 24, 5, 9, 0, 1, false, true⟩,
  ⟨48, 25, 5, 9, 1, 1, true, true⟩,
  ⟨18, 9, 4, 4, 0, 1, false, true⟩,
  ⟨19, 10, 4, 4, 1, 1, true, true⟩,
  ⟨20, 11, 3, 5, 0, 4, false, false⟩,
  ⟨25, 13, 4, 4, 4, 4, false, false⟩,
  ⟨26, 14, 5, 5, 0, 0, false, false⟩,
  ⟨36, 18, 5, 7, 0, 0, false, false⟩,
  ⟨37, 19, 5, 7, 0, 1, false, true⟩,
  ⟨38, 20, 5, 7, 1, 1, true, true⟩,
  ⟨49, 25, 4, 9, 3, 9, false, false⟩,
  ⟨50, 26, 5, 9, 4, 0, false, false⟩,
  ⟨55, 28, 4, 13, 1, 1, true, true⟩,
  ⟨56, 29, 1, 27, 1, 27, true, false⟩,
  ⟨72, 36, 5, 14, 0, 1, false, true⟩,
  ⟨73, 37, 5, 14, 1, 1, true, true⟩,
  ⟨84, 42, 9, 9, 1, 1, true, true⟩,
  ⟨85, 43, 4, 16, 4, 16, false, false⟩,
  ⟨108, 54, 7, 15, 1, 1, true, true⟩,
  ⟨169, 85, 9, 16, 9, 15, false, false⟩,
  ⟨170, 86, 13, 13, 0, 0, false, false⟩,
  ⟨230, 116, 7, 28, 6, 27, false, false⟩,
  ⟨30, 15, 4, 7, 0, 1, false, true⟩,
  ⟨31, 16, 4, 7, 1, 1, true, true⟩,
  ⟨32, 17, 3, 7, 3, 7, false, false⟩,
  ⟨62, 32, 7, 7, 6, 6, false, false⟩,
  ⟨182, 92, 7, 22, 6, 21, false, false⟩,
  ⟨240, 120, 7, 34, 0, 1, false, true⟩,
  ⟨241, 121, 7, 34, 1, 1, true, true⟩,
  ⟨242, 122, 9, 26, 7, 0, false, false⟩,
  ⟨360, 180, 7, 51, 0, 2, false, false⟩,
  ⟨361, 181, 7, 51, 1, 2, true, false⟩,
  ⟨421, 211, 7, 52, 6, 50, false, false⟩,
  ⟨422, 212, 9, 46, 7, 0, false, false⟩,
  ⟨840, 420, 9, 93, 0, 2, false, false⟩,
  ⟨841, 421, 9, 93, 1, 2, true, false⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem marked_cases_checked : ∀ i : Fin 51, markedEntry (markedCases[i.val]!) = true := by
  decide +kernel

structure HomogeneousCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  innerA : Nat
  tailA : Nat
  innerB : Nat
  tailB : Nat
  between : Nat
deriving Inhabited

def pickMode (mode count : Nat) : Nat :=
  if mode=0 then 0 else if mode=1 then min 1 count else count

def homogeneousColors (w : HomogeneousCase) (i j : Nat) : Nat :=
  1 + pickMode w.innerA (i*(i-1)/2) + pickMode w.tailA i +
  pickMode w.innerB (j*(j-1)/2) + pickMode w.tailB j + pickMode w.between (i*j)

def homogeneousEntry (w : HomogeneousCase) : Bool :=
  decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      decide (homogeneousColors w i j ≠ w.m)

def homogeneousCases : Array HomogeneousCase := #[
  ⟨11, 6, 2, 2, 1, 2, 1, 2, 2⟩,
  ⟨12, 6, 3, 2, 1, 2, 0, 1, 2⟩,
  ⟨13, 7, 3, 2, 2, 0, 1, 2, 2⟩,
  ⟨14, 8, 3, 2, 1, 2, 1, 2, 2⟩,
  ⟨20, 10, 3, 3, 1, 2, 2, 2, 2⟩,
  ⟨22, 11, 5, 3, 0, 0, 2, 2, 2⟩,
  ⟨23, 12, 4, 3, 0, 2, 2, 2, 2⟩,
  ⟨24, 12, 4, 3, 1, 2, 2, 2, 2⟩,
  ⟨35, 18, 5, 3, 2, 2, 1, 2, 2⟩,
  ⟨48, 24, 6, 4, 2, 2, 1, 1, 2⟩,
  ⟨60, 30, 6, 6, 1, 1, 2, 2, 2⟩,
  ⟨61, 31, 11, 2, 2, 1, 1, 2, 1⟩,
  ⟨74, 38, 6, 6, 2, 1, 2, 2, 2⟩,
  ⟨109, 55, 12, 3, 2, 0, 2, 2, 2⟩,
  ⟨110, 56, 12, 3, 2, 1, 2, 2, 2⟩,
  ⟨168, 84, 13, 5, 2, 2, 2, 1, 2⟩,
  ⟨180, 90, 11, 8, 2, 0, 2, 2, 2⟩,
  ⟨181, 91, 10, 9, 2, 0, 2, 2, 2⟩,
  ⟨420, 210, 16, 13, 2, 0, 2, 2, 2⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem homogeneous_cases_checked : ∀ i : Fin 19,
    homogeneousEntry (homogeneousCases[i.val]!) = true := by decide +kernel

#print axioms marked_cases_checked
#print axioms homogeneous_cases_checked

end OMA.EricksonBoundary
