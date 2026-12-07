# Independent ordinary review of the nested-square gap

I independently checked the [elementary argument](../constructive-alternative-v2/nested-square-gap.md). Its conclusion is valid for proper nested extensions in the stated four-block language when the two internal lengths have the same parity. For shorter internal length l at least 81, the appended length W is at least 2l−48. This is a necessary condition, without an assertion that any successful word exists.

The constants satisfy F=8·10²⁷/121<10²⁶ and 0<θ=(8L+1)/(8·10²⁷)<1. Appending a W-digit word A changes K to 10^W K+F(A−(10^W−1)θ), with the correction of absolute value less than F·10^W. The correction is odd since both K values are odd and 10^W is even, so it cannot vanish. With W=2h and square roots s,t, the integer c=t−10^h s is therefore nonzero and satisfies |c|<F·10^h/s.

Writing N=8+l, the prefix has exactly N digits and v+θ>10^(N−1). Combining this with |c|≥1 gives v+θ<F·10^(2h)<10^(2h+26). For N≥89 this rules out h≤31, including the equality boundary in the powers of ten.

The exact difference-of-squares identity gives
\[
121c^2-C_0-8TA=-10^{2h}C_0-242\cdot10^hsc.
\]
It is divisible by 10^h. Since 8T divides 10³⁰ and h≥32, d=(121c²−C₀)/(8T) is an integer and d−A is divisible by 10^(h−30). The sharper quotient is 125·10^(h−30), but the weaker divisibility used in the proof suffices. The inequality d>−1 proves d≥0.

Inspection of the four explicit blocks confirms that none contains two consecutive zeroes and that every block begins and ends with a nonzero digit. This property is invariant under concatenation. The last j=h−30 digits of A are within its actual W=2h digits and j≥2. The first two of those j digits cannot both be zero. Their value is therefore at least 10^(j−2), even if the first digit is zero. A nonnegative integer in this residue class is at least that residue, giving d≥10^(h−32).

It follows that c²>F·10^(h−32), while the earlier upper bound gives c²<F²·10^(2h)/K. Thus 10^(N−1)<K/F<10^(h+32), so integer h is at least N−32 and W≥2l−48. Iterating gives l_i≥24+3^i(l_0−24). Bounded increments in a mixed-parity nested sequence also fail because two of every three successive lengths share a parity.

This review used the explicit algebra and the finite block inspection. It did not run Lean, invoke the official checker, prove a global square, or establish infinitude of A087597.

| Reviewed file | SHA-256 |
|---|---|
| [Nested-square proof](../constructive-alternative-v2/nested-square-gap.md) | 0bdf47a06e6a8d0c737b49f84b842fa06e94aafb8256468c3ce2a19a8b4f1f31 |
| [Underlying construction](../constructive-alternative-v2/centered-word-construction.md) | c7dcc72c7a4638e2b311bbc0869ca83b0aff72d3cbebaacaafa1055ff93ffda4 |
