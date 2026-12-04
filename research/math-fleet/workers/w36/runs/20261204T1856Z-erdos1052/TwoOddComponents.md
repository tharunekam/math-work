# Exact classification of two distinct odd components

## Formal statement

For natural numbers a,x,y satisfying a>0, x and y odd, 3≤x<y, and

\[
(2^a+1)(x+1)(y+1)=2^{a+1}xy,
\]

`MathFleet.W36.TwoOddComponents.classify` proves exactly

\[
(a,x,y)=(1,5,9)\quad\text{or}\quad(a,x,y)=(2,3,5).
\]

The proof uses no primality or prime-power assumption on x or y. A second consequence, `product_eq_sixty_or_ninety`, proves 2^a xy=60 or 2^a xy=90. These are arithmetic classification lemmas, not a proof of global finiteness.

## Argument

Because x and y are distinct odd integers, y≥x+2≥5. Consequently

\[
3(x+1)\leq4x,\qquad5(y+1)\leq6y,
\]

and hence 5(x+1)(y+1)≤8xy. Put t=2^a. Multiplying by t+1 and using the exact balance gives

\[
10txy\leq8(t+1)xy.
\]

Since xy>0, t≤4. This is `binary_power_le_four`; that helper does not require a>0. For the classification, a>0 then gives a=1 or a=2.

When a=1, expanding the balance yields xy=3x+3y+3. If x≥6, then xy≥6y, which forces y≤x+1, contradicting the odd gap. Thus x≤5. The possibilities x=3 and x=5 follow from oddness and the lower bound. The first contradicts the equation; the second forces y=9.

When a=2, the expanded equation is 3xy=5x+5y+5. If x≥4, then xy≥4y, so 7y≤5x+5. This contradicts y≥x+2 and x≥4. Thus x=3, and substitution forces y=5.

The Lean proof follows these integer inequalities directly. It does not enumerate candidates up to a chosen numerical search cutoff and does not rely on a presumed factorization of a large number.

## Integration and limits

The exact prime-power bridge can apply this theorem after extracting and ordering the two odd full prime-power components of an upstream unitary perfect number. Distinctness, oddness, the lower bound, positivity of the binary exponent, and the exact balance must all be supplied by that bridge. The present file does not import `Erdos1052.erdos_1052`, and it does not certify a general bound on the number of components or on the binary exponent outside this two-component case.

The accompanying receipt records the exact source hash, Lean 4.33.1 command, pinned source commits, full compiler output, and axiom reports. It is a helper compilation receipt rather than the official checker receipt for a completed root solution.
