# Independent source and mathematical-scope review

Reviewed source: `../root/CoefficientKernel.lean`.

SHA-256: `836c70fd460874d4f4188b73300ebb29876b9b6defbd9b05900018f9354f94d8`.

This hash agrees with `../search/runtime-debug/CoefficientKernel.check.json`.
That receipt records Lean 4.33.1 exit 0 and the axioms `propext`,
`Classical.choice`, and `Quot.sound`. This review inspected the source and
receipt independently; it did not repeat the compiler invocation.

## Exact theorem scope

`tower n e` is the product

`product_(i=0)^(n-1) (X_i+...+X_(n-1))^(e_i)`.

Thus it is the product of reverse prefix sums, equivalently nested suffix
sums. Simultaneously reversing the variable order and the exponent vector
gives the usual forward-prefix product used in the MO121687 coefficient
evaluation. The theorem also allows an extra power `a` of the full sum.

At each step, the first variable appears only in that extra full-sum power
and the first tower factor. Combining them produces exponent `a+e_0`.
Extracting the first-variable exponent `k` gives `choose(a+e_0,k)` and leaves
power `a+e_0-k` of the remaining full sum. This is exactly the implemented
carry recurrence. `split_sumVars` and `split_rename` expose that factorization
through the multivariate-to-univariate polynomial equivalence.

There is no hidden total-degree assumption. If `k>a+e_0`, the binomial
coefficient is zero, so truncated natural subtraction cannot create a false
nonzero answer. At dimension zero, the empty variable sum is zero and the
remaining coefficient is one exactly when the carry is zero. This also
handles an exponent vector whose total degree is too small or too large.

The proof contains no `sorry`, declared auxiliary axiom, admitted equality,
or unchecked computation. It is an induction in dimension using the
ordinary binomial-coefficient formula for `(X+C)^r` and standard polynomial
coefficient lemmas. The displayed theorem is valid for all natural-number
input exponents and carries.

## Material limitations

The theorem proves one exact coefficient-extraction recurrence over rational
multivariate polynomials. It does not yet connect `tower` to the formal
original MO121687 statement, aggregate the subset and multinomial terms,
or establish any comparison between the left and right coefficients.
Accordingly it is a sound research helper, not a proof of MO121687 and not
an official OMA checker receipt for that target.

Review conclusion: the mathematical scope matches the stated helper purpose,
and no correctness or scope defect was found.
