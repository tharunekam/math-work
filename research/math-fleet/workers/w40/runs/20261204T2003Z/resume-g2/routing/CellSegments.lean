import CheckedLayout

namespace W40BitRoute

theorem all_after {α : Type} (xs : List α) (test : α → Bool) (i size : Nat)
    (chunk : ((xs.drop i).take size).all test = true)
    (tail : (xs.drop (i+size)).all test = true) : (xs.drop i).all test = true := by
  have joined := congrArg (fun q => q.all test) (List.take_append_drop size (xs.drop i))
  rw [List.all_append,chunk,List.drop_drop,tail] at joined
  exact joined.symm

end W40BitRoute
