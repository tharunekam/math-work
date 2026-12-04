# Finite features: exact exclusions and remaining questions

All statements here concern the explicitly defined synchronous finite event
model. They do not assert an adaptive strategy, an ordinal counterexample, or
any verdict on Erdős 592.

## Equal global features do not suffice

The common first profile is X=(1,2,3,2,1). Take

- Y_AB=(2,2,2,2),
- Y_AC=Y_BC=(2,1,1,2).

All three Y profiles have the same maximum, endpoints, positions of their
first and last maxima, and every nonempty prefix and suffix maximum. Yet the
all-gap closure certificate `equal-max-end-obstruction.json` contains 1,582
states, checks all 2,099 permitted transitions, and has no terminal state.
The independent checker does not use the search solver's greedy height rule.
Minima, counts of level-two gaps, and the internal span Y[1:3] distinguish
these profiles. Equal global maxima and endpoint data therefore cannot replace
the required compatibility hypothesis.

Among the earlier 164 rejected common-X/binary-Y cases, 88 have equal global
Y maxima and four also have equal Y endpoints. A filter that additionally
records Y immediately before and after X's first and last global maxima
leaves no reject. In that particular length-six dataset it records every Y
gap, so that zero is not evidence for a useful bounded-feature theorem.

## A limited probe with genuinely unobserved gaps

The parent then tested that richer signature on five one-entry extensions of
the pyramid X and on the double-pyramid X=(1,2,3,2,1,2,3,2,1). The exact
families and algorithm are in `critical_feature_probe.py`. Each pair has the
same X but may have a different binary Y, subject to equal signature. All
4,164 nonuniform triples admitted a schedule, independently checked by
reconstructing the complete traces and six gap profiles. This is finite
evidence only. It does not cover arbitrary lengths, different first profiles,
or the causal header choices of the actual games.

The recorded command used Python stdin. The preserved script adds only its
explanatory module docstring to that executed body; the receipt distinguishes
the observed execution from this later saved source. It is not a Lean check.

## The signature still omits data used by the proved templates

For X=(2,1,2,1,3,2,1,1), compare

- Y_A=(1,1,1,1,1,2,1),
- Y_B=(1,2,1,1,1,1,1).

The maximum, endpoints, two gaps around the unique maximum of X, minimum,
and number of twos agree. But the maximum before that X maximum is one for
Y_A and two for Y_B. Hence S(4)'s prefix bound holds for Y_A and fails for
Y_B. This does not prove an incompatible triple; it proves that the signature
does not even determine applicability of that known all-length construction.
Maxima of such internally selected spans are additional finite-valued
statistics available to the finite-history prediction lemma.

There is still no theorem saying a fixed finite feature set guarantees
compatibility. Nor does a static compatibility result alone supply coherent
adaptive histories. Later selection from a predicted finite table does not
force different table entries equal.
