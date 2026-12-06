private def activeLower (childLevel b D : ℕ) (xs : List ℕ) : ℕ :=
  if childLevel = 0 then b else max b (D / (6 * xs.prod - D))

private def activeChildren (childLevel b D : ℕ) (xs : List ℕ) (z : ℕ) :=
  genChildren (activeLower childLevel b D xs) D xs z

