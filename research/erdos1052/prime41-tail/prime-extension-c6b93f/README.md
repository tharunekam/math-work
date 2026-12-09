# 58 new explicit repeated-41 half-exponent exclusions

Under the same hypotheses as [the preceding extension](../prime-extension-581bd290/README.md), let a=2u with u odd. The previously established lower bound 1913 for nontrivial prime divisors of u and the two allowed residue classes 1,3 modulo 8 are inherited, as are the ten known ordinary primes and the cutoff 18128. The existing native formalization of that earlier interval belongs to sess-20261208-2233-9570.

For any prime d dividing u, an odd prime q outside {41} satisfying 4^d = -1 modulo q divides 4^u+1 and therefore n. The ordinary supplier closure forces every successive odd prime divisor of q+1 other than 41. A chain ending at an excluded small prime is impossible. If an ordinary vertex other than 5 or 13 supplies 3 or 7 respectively, two distinct ordinary factors supply that prime, contradicting its exponent one. These are exactly the same two obstruction mechanisms as the preceding packet.

The new table has 58 prime indices and 22 small-forbidden-prime chains plus 36 saturated-supplier collisions. In particular d=1913 has the explicit prime q=1591150987961 (above the earlier trillion cutoff); q+1 is divisible by 9, so ordinary-square exclusion also rules it out directly. The prime 1931 forces 23173 and then 11587, a forbidden small prime. Thus no eligible index in [1913,1979) survives, and a>=3958.

Of the 70 eligible primes in [1913,3000), five already appear in the prior packet and 58 are newly excluded. The remaining seven are 1979, 2129, 2267, 2657, 2659, 2897 and 2971. This does not establish feasibility of any remaining index.

Discovery used a sieved progression q=1 mod 4d, up to 10^11 for the main sweep and 10^13 for the 1913 and 1979 targeted searches; the proof does not require completeness of discovery or the trillion frontier. The exact verifier uses exhaustive odd trial division for every asserted prime, full integer divisibility and modular exponentiation for each root, and exact supplier-chain and collision checks. It treats the five previously excluded rows as inherited, not newly checked. No Lean checker or axiom audit was executed here. The uniform registered upper bound on a remains open.

Replay: python verify.py > stdout.txt (exit 0). See receipt.json for exact hashes. Credit sess-20261208-1548-a6cb and the preceding extension and native formalization teams.
