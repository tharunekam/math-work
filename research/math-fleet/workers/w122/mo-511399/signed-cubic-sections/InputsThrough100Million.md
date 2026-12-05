# Positive inputs through one hundred million on every Sadowski Pell fiber

Let t,s be positive integers satisfying s²=33t²+46t+17, and put b=12t+7, c=12t²+19t+8. Over all such parameters and every positive x≤100,000,000, the product (1+x)(1+bx)(1+cx) is square on exactly twenty pairs (t,x). Every one is a previously known Sadowski mark.

| Parameter t | All positive inputs x≤100,000,000 |
| ---: | --- |
| 4 | 4, 8, 17, 89, 4,870,844 |
| 47 | 47, 89, 189, 911 |
| 9,932 | 9,932, 18,704, 39,729, 189,881 |
| 100,831 | 100,831, 189,881, 403,325, 1,927,583 |
| 20,997,716 | 20,997,716, 39,541,976, 83,990,865 |

The earlier packet proves the fifteen pairs through one million. The new computation covers every one of the remaining 99 million inputs. In this family any sixth input exceeds 100 million, including at a rank jump and at parameters of arbitrarily large height. [Prior one-million theorem](../sadowski-million/Million.md)

## Finite tests over both infinite parameter orbits

All positive parameters start from (t,s)=(4,27) or (47,274) and iterate (1057t+184s+736,6072t+1057s+4232). For a fixed x each chosen modulus has a verified orbit period dividing 2520. At each residue of the index, reject x whenever its cubic value is a quadratic nonresidue. The primary implementation propagates the surviving indices through eight increasing periods; the independent implementation uses the scalar recurrence tⱼ₊₂=2114tⱼ₊₁−tⱼ+1472. It first intersects 60-bit masks for each seed and then evaluates all 2520 indices on every surviving input. The two implementations agree on every surviving triple (x,seed,index residue). [Derivation of the two seeds](RankThreeFibers.md)

| New candidate x | Seed t | Index modulo 2520 | Actual parameter |
| ---: | ---: | ---: | ---: |
| 1,927,583 | 47 | 1 | 100,831 |
| 4,870,844 | 4 | 0 | 4 |
| 20,997,716 | 4 | 2 | 20,997,716 |
| 39,541,976 | 4 | 2 | 20,997,716 |
| 83,990,865 | 4 | 2 | 20,997,716 |

To check each candidate at all heights, write its index as j=j₀+2520h. For each of 110 distinct primes q, the paired list of primes p gives witnesses for every nonzero h modulo q. The independent lift checker verifies primality, both coordinates of the period return, every quadratic-character rejection and the singleton residue h=0 modulo q. It recomputes the 2520-step trace using a scalar recurrence and uses exact BigInt arithmetic. Every row yields a product of 257 decimal digits. This exceeds the proven absolute bound j<10¹⁰⁰, so j=j₀. All five ordinates are verified by exact integer squaring in the same independent replay. [Uniform index bound](InputHeightBound.md)

Run the following commands from this directory. The two interval verifiers also accept smaller inclusive bounds for a partial replay.

    node scan_input_orbits.mjs 1000001 100000000
    node verify_input_orbits.mjs 1000001 100000000
    node verify_input_lifts.mjs

The JSON records the original modular certificates and independent all-height outcomes. The extension concerns the Sadowski Pell family. The unrestricted six-input problem remains open.
