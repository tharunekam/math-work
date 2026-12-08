import StarData
namespace W9061604StarKernel
theorem allEleven (p : Nat → Bool)
    (h0 : p 0 = true)
    (h1 : p 1 = true)
    (h2 : p 2 = true)
    (h3 : p 3 = true)
    (h4 : p 4 = true)
    (h5 : p 5 = true)
    (h6 : p 6 = true)
    (h7 : p 7 = true)
    (h8 : p 8 = true)
    (h9 : p 9 = true)
    (h10 : p 10 = true) : vertices.all p = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10] : List Nat).all p = true
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.true_and]
end W9061604StarKernel
