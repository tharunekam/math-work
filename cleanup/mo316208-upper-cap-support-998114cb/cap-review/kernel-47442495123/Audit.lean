import ExactTileC90

example : ∀ chosen : _root_.ExactTileC90.Tile → Prop,
    ¬ _root_.ExactTileC90.DegreeCover chosen := @_root_.ExactTileC90.noDegreeCover

#print axioms _root_.ExactTileC90.noDegreeCover
