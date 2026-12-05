# Minimum exception counts for the archived H10 and H15 integer sets

At the archived prime of each input, the regular graph chosen for the W96 certificate is the unique modular graph that covers the most marks with one integer lift per label. The H10 optimum requires 34 exceptions. The H15 optimum requires 242. The next best graph covers only 333 and 2,973 marks respectively. Both optimum counts include one duplicate integer lift of a regular label.

| Input | Prime | Total marks | Best graph | Next best graph | Off the best modular graph | Additional duplicate lift |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| H10 | 1,039 | 1,025 | 991 | 333 | 33 | 1 |
| H15 | 33,287 | 32,769 | 32,527 | 2,973 | 241 | 1 |

Parameters differing by a presentation of the same modular graph have the same score. The score counts exponent columns which contain a matching input mark. A distinct integer set built at the same prime can have a different optimum. [Full integer receipts](packet-agreement.json)

## The classical graph agreement bounds

Fix a primitive root h of an odd prime p, put N=p−1, and write j=x mod N, X=hʲ and y=x mod p. A unit-affine Ruzsa graph has the form

    y = A Xᵘ + b,     A ≠ 0, gcd(u,N)=1.

Indeed decoding d=v(x+t) with generator g gives b=−t mod p, A=v⁻¹gᵛᵗ and u=v log_h(g) mod N. Conversely any such triple is realizable. Take g=hᵘ, v≡1 mod N, v≡A⁻¹ mod p, t≡0 mod N and t≡−b mod p, using the Chinese remainder theorem. Thus the comparison covers all generators, unit multipliers, rotations and allowed lifts. [Ruzsa, §4](https://doi.org/10.4064/aa-65-3-259-282)

Two graphs with the same b and distinct exponents u,v can agree in at most gcd(u−v,N) columns. Division reduces the comparison to a single power equation in the cyclic group. Equal exponents with distinct coefficients have no agreement. This is the classical zero-vertical-shift Welch-array cross-correlation calculation. The universal half-order bound and its sharpness for primes one modulo four are also classical. [Drakakis and Rickard, Theorem 3](https://www.conferences.hu/mtns2010/proceedings/Papers/050_493.pdf) · [Titlebaum and Maric](https://doi.org/10.1109/ICASSP.1990.116189)

For different b, a coincidence satisfies A Xᵘ−B Xᵛ=C with C≠0. If X and tX are both roots for t≠1, they determine a linear system for Xᵘ and Xᵛ. If tᵘ=tᵛ, the two equations give tᵘC=C, impossible because u is a unit modulo N. Otherwise the system is nonsingular and fixes X uniquely. Every ordered pair of distinct roots therefore has a different nonidentity quotient. If there are r roots, r(r−1)≤p−2. The same bound covers equal exponents, when there is at most one root. This specializes the finite-field trinomial root bound. [Kelley–Owen theorem as stated in Lemma 3](https://arxiv.org/html/2506.12559v2#S2)

## Computing the exact runner-up

The actual input marks outside the baseline graph occupy only 31 distinct exponent columns in H10 and 240 in H15. A competitor's score is bounded by this count plus its agreement with the baseline. For a different b this gives at most 63 and 422, using the trinomial bound. For the same b, inspect gcd(u−v,N) for every unit v other than u. The maximal gcd is 346 at H10, attained by one exponent, and 3,026 at H15, attained by nine. Every other such exponent has total score at most 37 or 2,198 respectively.

For each remaining exponent v the verifier simultaneously counts all intercepts. An input point with y≠b belongs to the unique intercept c=log_h(y−b)−vj mod N. Deduplicating the pair (j,y) removes repeat lifts. Thus the size of each intercept class is exactly its graph score. The H10 runner-up has exponent 49 and intercept 731 in base 3. At H15 all nine tested exponents attain 2,973 with intercept 13,465 in base 5. Direct substitution into the modular equations independently checks every winning score. The minimum counts and their numerical gaps are specific to these two input lists.

Replacing one mark changes any one graph score by at most one, even if the old or new mark repeats a represented label. The difference of two scores consequently changes by at most two. The baseline modular graph stays the unique optimizer after at most 328 arbitrary replacements in H10, or 14,776 in H15.

The standard-library verifier authenticates the original mark files against their SHA-256 digests, computes the exact scores, and checks the agreement inequalities on all 100,846 unordered pairs of affine monomial graphs over the primes 5, 7 and 11. Run `python3 check_packet_agreement.py INPUT_H10.json INPUT_H15.json` to replay. These are integer and finite-field certificates. The separate Lean field workflows certify their own theorem lists. [Verifier](check_packet_agreement.py) · [Original regular-graph packet](../../field-lemmas/FIELD-PACKETS.md)
