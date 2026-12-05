import FleetHelpers.TwelveTriangleSource
namespace FleetHelpers.TriangleDictionary.Twelve.Facets
open FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem append_rows {a b : List (List Nat × Nat)} {x y : List (Nat × List Nat)}
    (h : a.map (row 12) = x) (g : b.map (row 12) = y) :
    (a ++ b).map (row 12) = x ++ y := by
  rw [List.map_append, h, g]

def rows : List (Nat × List Nat) := (rows0 ++ (rows1 ++ (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ rows18))))))))))))))))))

theorem table_eq : table 12 = rows :=
  (congrArg (List.map (row 12)) source_words).trans (append_rows chunk0 (append_rows chunk1 (append_rows chunk2 (append_rows chunk3 (append_rows chunk4 (append_rows chunk5 (append_rows chunk6 (append_rows chunk7 (append_rows chunk8 (append_rows chunk9 (append_rows chunk10 (append_rows chunk11 (append_rows chunk12 (append_rows chunk13 (append_rows chunk14 (append_rows chunk15 (append_rows chunk16 (append_rows chunk17 chunk18))))))))))))))))))

theorem clauses_eq (mask : Nat) : triangleClauses 12 mask = select mask rows :=
  triangleClauses_eq table_eq mask

end FleetHelpers.TriangleDictionary.Twelve.Facets
