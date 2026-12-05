import FleetHelpers.TwelveTriangleComposition

namespace FleetHelpers.TriangleDictionary.Twelve

open FleetHelpers.CoreDegreeFrontier

abbrev rows := Facets.rows

theorem table_eq : table 12 = rows := Facets.table_eq

theorem clauses_eq (mask : Nat) : triangleClauses 12 mask = select mask rows :=
  Facets.clauses_eq mask

end FleetHelpers.TriangleDictionary.Twelve
