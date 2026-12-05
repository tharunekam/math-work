/-- Divide a polynomial in ascending powers by a divisor whose constant
coefficient is nonzero. The degree bound controls the quotient length. -/
private def spectralQuotient (divisor : List ℚ) : Nat → List ℚ → List ℚ
  | 0, _ => []
  | n+1, p =>
    let c := p.headD 0 / divisor.headD 0
    let rest := IntervalPolynomial.plus p (divisor.map (fun t => -(c*t)))
    c :: spectralQuotient divisor n rest.tail

/-- Undo the square and endpoint factors used by the interval witness and
then invert its affine coordinate change. -/
private def spectralCore (p : List ℚ) (scale : ℚ) (left right : Bool)
    (square : List ℚ) : List ℚ :=
  let l := if left then [1,1] else [1]
  let r := if right then [1,-2] else [1]
  let q := IntervalPolynomial.trim p
  let divisor := IntervalPolynomial.trim
    ((IntervalPolynomial.times (IntervalPolynomial.times l r)
      (IntervalPolynomial.times square square)).map (scale*·))
  let normalized := spectralQuotient divisor (q.length + 1 - divisor.length) q
  IntervalPolynomial.trim (IntervalPolynomial.affine (-1) (3/2) normalized)

private def spectralSign (p : List ℚ) (scale : ℚ) (left right : Bool)
    (square : List ℚ) (depth : Nat) : SignWitness :=
  ⟨scale, left, right, square, spectralCore p scale left right square, depth⟩
