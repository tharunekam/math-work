import IndexedImage

namespace CapDP.IndexedScale.Keys56
open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage

def child : Children
  | 0, _ => 0
  | n+1, d =>
    let table : Array (Array Nat) := #[
      #[0, 0, 0, 0],
      #[1, 0, 0, 0],
      #[2, 0, 0, 0],
      #[0, 0, 0, 1],
      #[0, 0, 4, 0],
      #[0, 1, 0, 0],
      #[0, 6, 0, 0],
      #[3, 7, 5, 0],
      #[0, 0, 0, 2],
      #[0, 0, 9, 0],
      #[0, 8, 0, 10],
      #[0, 3, 0, 5],
      #[0, 0, 0, 12],
      #[0, 11, 0, 0],
      #[0, 14, 0, 0],
      #[0, 0, 0, 13],
      #[0, 0, 0, 16],
      #[0, 0, 0, 17],
      #[0, 0, 0, 18],
      #[0, 15, 0, 0],
      #[0, 20, 0, 0],
      #[0, 21, 0, 0],
      #[0, 0, 0, 19],
      #[0, 0, 0, 23],
      #[0, 0, 0, 24],
      #[0, 0, 0, 25],
      #[0, 22, 0, 0],
      #[0, 27, 0, 0],
      #[0, 28, 0, 0],
      #[0, 0, 0, 26],
      #[0, 0, 0, 30],
      #[0, 29, 0, 0],
      #[0, 32, 0, 0],
      #[0, 33, 0, 0],
      #[0, 0, 0, 31],
      #[0, 0, 0, 35],
      #[0, 0, 0, 36],
      #[0, 0, 0, 37],
      #[0, 34, 0, 0],
      #[0, 39, 0, 0],
      #[0, 40, 0, 0]]
    (table[n]!)[d.val]!

def contexts : Array Context := #[
  none,
  some (⟨true, none⟩,0),
  some (⟨true, none⟩,1),
  some (⟨false, some true⟩,2),
  some (⟨false, some true⟩,3),
  some (⟨false, some true⟩,4),
  some (⟨false, some true⟩,5),
  some (⟨false, some true⟩,6),
  some (⟨false, some true⟩,7),
  some (⟨false, some true⟩,8),
  some (⟨false, some true⟩,9),
  some (⟨false, some true⟩,10),
  some (⟨false, some true⟩,11),
  some (⟨false, some true⟩,12),
  some (⟨false, some true⟩,13),
  some (⟨false, some true⟩,14),
  some (⟨false, some true⟩,15),
  some (⟨false, some true⟩,16),
  some (⟨false, some true⟩,17)]

def entries : Array Entry := #[
  ⟨0,⟨1,1,0⟩⟩,
  ⟨1,⟨2,2,0⟩⟩,
  ⟨1,⟨2,4,7⟩⟩,
  ⟨1,⟨4,0,7⟩⟩,
  ⟨1,⟨4,6,0⟩⟩,
  ⟨2,⟨3,3,0⟩⟩,
  ⟨2,⟨3,5,60⟩⟩,
  ⟨2,⟨3,9,7⟩⟩,
  ⟨2,⟨5,0,7⟩⟩,
  ⟨2,⟨5,0,60⟩⟩,
  ⟨2,⟨5,7,0⟩⟩,
  ⟨3,⟨12,0,7⟩⟩,
  ⟨3,⟨12,8,0⟩⟩,
  ⟨3,⟨12,10,60⟩⟩,
  ⟨4,⟨13,0,7⟩⟩,
  ⟨4,⟨13,0,60⟩⟩,
  ⟨4,⟨13,11,0⟩⟩,
  ⟨5,⟨16,0,7⟩⟩,
  ⟨5,⟨16,0,60⟩⟩,
  ⟨5,⟨16,14,0⟩⟩,
  ⟨6,⟨17,0,7⟩⟩,
  ⟨6,⟨17,0,60⟩⟩,
  ⟨6,⟨17,15,0⟩⟩,
  ⟨7,⟨18,0,7⟩⟩,
  ⟨7,⟨18,0,60⟩⟩,
  ⟨7,⟨18,20,0⟩⟩,
  ⟨8,⟨19,0,7⟩⟩,
  ⟨8,⟨19,0,60⟩⟩,
  ⟨8,⟨19,21,0⟩⟩,
  ⟨9,⟨23,0,7⟩⟩,
  ⟨9,⟨23,0,60⟩⟩,
  ⟨9,⟨23,22,0⟩⟩,
  ⟨10,⟨24,0,7⟩⟩,
  ⟨10,⟨24,0,60⟩⟩,
  ⟨10,⟨24,27,0⟩⟩,
  ⟨11,⟨25,0,7⟩⟩,
  ⟨11,⟨25,0,60⟩⟩,
  ⟨11,⟨25,28,0⟩⟩,
  ⟨12,⟨26,0,7⟩⟩,
  ⟨12,⟨26,0,60⟩⟩,
  ⟨12,⟨26,29,0⟩⟩,
  ⟨13,⟨30,0,7⟩⟩,
  ⟨13,⟨30,0,60⟩⟩,
  ⟨13,⟨30,32,0⟩⟩,
  ⟨14,⟨31,0,7⟩⟩,
  ⟨14,⟨31,0,60⟩⟩,
  ⟨14,⟨31,33,0⟩⟩,
  ⟨15,⟨35,0,7⟩⟩,
  ⟨15,⟨35,0,60⟩⟩,
  ⟨15,⟨35,34,0⟩⟩,
  ⟨16,⟨36,0,7⟩⟩,
  ⟨16,⟨36,0,60⟩⟩,
  ⟨16,⟨36,39,0⟩⟩,
  ⟨17,⟨37,0,60⟩⟩,
  ⟨17,⟨37,40,0⟩⟩,
  ⟨18,⟨38,41,0⟩⟩]

def links : Array (List (Nat × Nat)) := #[
  [],
  [(0,0)],
  [(28,0)],
  [],
  [(3,0)],
  [(0,1)],
  [(240,2)],
  [(28,1)],
  [],
  [(242,3)],
  [(2,4)],
  [],
  [(1,5), (3,10), (1937,6), (1939,9)],
  [(241,7), (243,8)],
  [],
  [(243,11)],
  [(3,12), (1939,13)],
  [],
  [(243,14)],
  [(3,16), (1939,15)],
  [],
  [(243,17)],
  [(3,19), (1939,18)],
  [],
  [(243,20)],
  [(3,22), (1939,21)],
  [],
  [(243,23)],
  [(3,25), (1939,24)],
  [],
  [(243,26)],
  [(3,28), (1939,27)],
  [],
  [(243,29)],
  [(3,31), (1939,30)],
  [],
  [(243,32)],
  [(3,34), (1939,33)],
  [],
  [(243,35)],
  [(3,37), (1939,36)],
  [],
  [(243,38)],
  [(3,40), (1939,39)],
  [],
  [(243,41)],
  [(3,43), (1939,42)],
  [],
  [(243,44)],
  [(3,46), (1939,45)],
  [],
  [(243,47)],
  [(3,49), (1939,48)],
  [(243,50)],
  [(3,52), (1939,51)],
  [(3,54), (1939,53)]]

def findLink : List (Nat × Nat) → Nat → Nat
  | [], _ => entries.size
  | (tag, dest)::rest, code =>
    if tag = code then dest else findLink rest code

def hints : Hints := fun idx i g t =>
  findLink (links[idx]?.getD []) (i.val + 4*g.val + 32*t.val)

theorem checked : allOK child contexts entries hints = true := by decide +kernel

def profile : List RowSpec := [⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨false, some true⟩, ⟨true, none⟩, ⟨true, none⟩]

theorem spells : Spells contexts 18 profile := by
  exact Spells.cons (nxt := 17) rfl (Spells.cons (nxt := 16) rfl (Spells.cons (nxt := 15) rfl (Spells.cons (nxt := 14) rfl (Spells.cons (nxt := 13) rfl (Spells.cons (nxt := 12) rfl (Spells.cons (nxt := 11) rfl (Spells.cons (nxt := 10) rfl (Spells.cons (nxt := 9) rfl (Spells.cons (nxt := 8) rfl (Spells.cons (nxt := 7) rfl (Spells.cons (nxt := 6) rfl (Spells.cons (nxt := 5) rfl (Spells.cons (nxt := 4) rfl (Spells.cons (nxt := 3) rfl (Spells.cons (nxt := 2) rfl (Spells.cons (nxt := 1) rfl (Spells.cons (nxt := 0) rfl (Spells.nil rfl))))))))))))))))))

theorem inclusion (ins outs : List PairDigit) (digits : List Digit)
    (reads : Reads child 38 ins) (labels : Labels profile ins digits outs)
    (physical : accept (word profile digits)=true) : Reads child 41 outs := by
  exact indexed_inclusion child (fun _ => rfl) contexts entries hints checked
    profile 18 55 38 41 spells rfl ins outs digits reads labels physical

end CapDP.IndexedScale.Keys56
