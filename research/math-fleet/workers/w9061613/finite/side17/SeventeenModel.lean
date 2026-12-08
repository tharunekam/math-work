import SeventeenBox
namespace PentominoSeventeen.Local
structure Shape where
  a : Nat
  b : Nat
  count : Nat
  rows : 2≤a
  columns : 2≤b

abbrev Tile (S : Shape) := Fin S.a × Fin S.b × Fin 2 × Fin 2
abbrev Position (S : Shape) := Fin (S.a+1) × Fin (S.b+1)
abbrev Key (S : Shape) := Sum (Tile S) (Fin S.count)
def area (S : Shape) := Box.area S.a S.b
def tileAt {S : Shape} (t : Tile S) := Box.tile S.b t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val
def holeAt (S : Shape) (p : Position S) := Box.square S.b p.1.val p.2.val
def piece {S : Shape} (positions : Fin S.count → Position S) : Key S → Nat
  | .inl t => tileAt t
  | .inr h => holeAt S (positions h)
def chosen {S : Shape} (tiles : Tile S→Prop) : Key S → Prop
  | .inl t => tiles t
  | .inr _ => True

structure Data (S : Shape) (full : Nat) where
  tiles : Tile S→Prop
  positions : Fin S.count → Position S
  represents : ∀ j<area S, full.testBit j=true ↔
    ∃ key : Key S, chosen tiles key ∧ (piece positions key).testBit j=true
  separates : ∀ x y : Key S, chosen tiles x → chosen tiles y → x≠y → ∀ j<area S,
    (piece positions x).testBit j=true → (piece positions y).testBit j=false

end PentominoSeventeen.Local
