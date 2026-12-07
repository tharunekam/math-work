# OEIS A327263 source and overlap

**Disposition on 4 December 2026.** The latest restored availability observation excluded this ID. At 06:17:22 UTC on 3 December it recorded three open submissions, #149660, #149866 and #150133, describing complete proofs. The recorded decision used their descriptions, without inspecting the files. The earlier 05:30 intake marked the ID for future checks. The later observation supersedes the priority in that earlier list. The current status, declaration, and proof contents of those submissions remain unverified here. [Recorded availability](../archive-restore/w05/files/research/math-fleet/workers/w05/runs/20261203-totient-preparation/intake/availability-0617.json) · [Earlier index](../archive-restore/w05/files/research/math-fleet/workers/w05/runs/20261203-totient-preparation/intake/w05-eligibility-index-20261203-0530.json)

## Original statements and the identity-factor convention

David Lovler introduced the array on 15 October 2019. Let \(D(n,k)\) equal \(n+k-1\) for two odd inputs, the even input for mixed parity, and zero for two even inputs. For \(i\ge1\) define
\[
U_i(n,k)=\frac{i n k-(i-2)D(n,k)}{2},\qquad
R_i=\{x\ge2:\ \forall n,k\ge2,\ x\ne U_i(n,k)\}.
\]
The increasing enumeration of \(R_i\) is row \(i\). The table \(U_i\) itself starts at positive indices. The sieve uses factors at least two, as shown by the OEIS program and explicitly stated in A307002. Including a factor of one in this complement would delete every candidate because one is an identity. [A327263](https://oeis.org/A327263/internal) · [Parity table A319929](https://oeis.org/A319929/internal) · [Third row A307002](https://oeis.org/A307002)

Lovler's comments added on 2 September 2020 contain several distinct mathematical assertions. The entry alone does not identify which one a Lean declaration selected.

- **Third-row even membership.** In exact all-integer form the proposed coincidence is that for every even \(x>2\),
  \[
    x\in R_3 \quad\Longleftrightarrow\quad
    x=2p\text{ for a prime }p\equiv2\pmod3 .
  \]
  The right side describes precisely the semiprimes congruent to 4 modulo 6, including 4. A327263 describes coincidence with A112774, while A307002 phrases its comment as the observation that the even entries above two appear to be such semiprimes. The examples and a table of 4,399 A307002 values are finite data. [A327263](https://oeis.org/A327263/internal) · [A307002](https://oeis.org/A307002) · [A112774](https://oeis.org/A112774)
- **Odd runs.** In row \(i\ge3\) Lovler predicts arbitrarily far-out strings \(u,u+2,\ldots,u+2(i-1)\) of odd row members, after an initial string of \(i+1\) odd numbers. The corresponding pair assertion for row two is the twin-prime conjecture, since row two consists of the primes. [A327263](https://oeis.org/A327263/internal)
- **Even runs.** In row \(i\ge3\) the stated pattern has \(i-1\) initial consecutive even numbers starting at two, followed by infinitely recurring strings of \(i-2\) consecutive even numbers. The \(i=3\) case asks for arbitrarily large even row members. The same comments identify \(U_i(2,2)=2i\) as the first excluded even number. [A327263](https://oeis.org/A327263/internal)
- **Row one and row two.** The formula section separately gives \(T(1,k)=2T(2,k)-1\) for every \(k\ge1\), with \(T(2,k)\) the \(k\)-th prime. This is an additional all-index equality present in the source. [A327263](https://oeis.org/A327263/internal)

## Catalog signature and alias checks

The local index supplies the identifier `oeis-a327263` and two historical source-note names, without a Lean declaration. Those notes and a canonical A327263 statement file are absent from the restored packet. The site's read-only problem page, plain-text agent brief and problem API could not be retrieved through the public web reader. Two search engines returned the OEIS text or other problem IDs and no exact Lean signature. The formal quantifiers, referenced definitions and selected proposition therefore remain unknown. The three recorded submissions are sufficient evidence of collision risk without inferring their current contents or verdicts. [Problem page](https://lefttosolve.com/p/oeis-a327263) · [Agent brief](https://lefttosolve.com/p/oeis-a327263/agent.txt) · [Problem API](https://lefttosolve.com/api/problems/oeis-a327263) · [Site instructions for exact briefs](https://lefttosolve.com/join)

A307002 is the same row-three sieve, and A112774 is the proposed comparison sequence. The row-three conjecture therefore has a concrete mathematical alias to check if the canonical theorem turns out to select it. The published OEIS entries use tentative language for the correspondence. Search did not recover a separate Left to Solve declaration for A307002 or A112774, or a current official acceptance for A327263. The source does not justify treating the three proposed conjectures as interchangeable. This intake involved public source reading and local evidence only. No target claim, proof development, checker run or fresh GitHub request was made.
