# Exact periods of the fifteen level-24 seeds

For every pair `(d,q)` in the [level-24 certificate](../certificates.json) and every natural exponent `e`,

```text
q divides 53^e + 1    if and only if    e mod (2^25 d) = 2^24 d.
```

For example, 459135527157761 divides the numerator precisely at exponents congruent to 1493172224 modulo 2986344448. Its successor is divisible by 49, so all exponents in this class are excluded if 53 is the only repeated odd prime of a unitary perfect number. The fifteen seeds give fourteen additional irredundant exclusions because 29 divides 203.

## Integer verification

Set `N = 2^25 d`. In each row, modular exponentiation gives `53^N = 1` modulo `q`. For every prime divisor `p` of `N`, the [residue table](orders.json) records a value of `53^(N/p)` different from one modulo `q`. These checks prove that the multiplicative order is exactly `N`. Indeed, the order divides `N`, and any proper divisor of `N` divides `N/p` for some prime `p`. The half-period has residue `q-1`. Multiplying this residue by itself gives one, so any exponent with residue `q-1` differs from the half-period by a multiple of the full order.

Run the independent verification from the directory containing this file.

```sh
python3 -I verify.py ../certificates.json
```

The script factors the period and recomputes every entry using Python's modular exponentiation.
