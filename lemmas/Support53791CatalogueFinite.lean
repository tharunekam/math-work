import Support53791CatalogueInputs

namespace Erdos1052.Support53791.Catalogue

theorem five (f : Nat → Bool) (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true) (h4 : f 4 = true) : (List.range 5).all f = true := by
  have eq : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [eq]
  simp [h0, h1, h2, h3, h4]

theorem eight (f : Nat → Bool) (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true) (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true) : (List.range 8).all f = true := by
  have eq : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [eq]
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

end Erdos1052.Support53791.Catalogue
