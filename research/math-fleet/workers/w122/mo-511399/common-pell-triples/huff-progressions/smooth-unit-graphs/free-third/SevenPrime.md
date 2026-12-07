# Seven-prime first-pair destinations with an arbitrary third coefficient

The arbitrary-third theorem of [EveryThirdCoefficient.md](EveryThirdCoefficient.md) extends from primes 2,3,5,7,11 to primes 2,3,5,7,11,13,17. For any six-input model and for EACH of its three pairs a<b, one of the twelve rational numbers a(1+bx)/(b−a), b(1+ax)/(b−a) has a prime factor greater than 17. Neither the third coefficient nor the origin is constrained in size or prime support.

The input, parameter reduction, local residue check and arbitrary-multiplier norm bound are exactly those in the five-prime theorem. The producer first builds all normalized first-pair height pools from the complete 545 and 1,433 ABC lists. It then enumerates potential scale divisors g of the candidate heights. Every six-set occurs once, on the scale equal to its gcd. This normalized g encompasses every actual scaling of the first pair because the transformed third coefficient g c/gcd(a,b) is an integer. The finite-depth search intersects each partial choice's complete residue sets modulo 8,9,5,7,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61. An empty residue mask eliminates all completions of that partial choice. On reaching six, it checks the gcd equals g.

At seven primes there are 274 scale/pair blocks. The recursive program visited 91,530 choices, rejected 80,295 branches and retained 759 six-sets. At six primes the respective counts are 101,19,574,16,138 and317. The four- and five-prime frontier lists independently match their earlier complete combination enumeration.

Each surviving six-set contains a triple whose three individual classes sf(t_i d_i) are distinct. Choose 34 triples at six primes and89 at seven primes so they cover all surviving six-sets. Each selected triple is certified once by the unchanged norm/Matveev algorithm. Then test every finite C against all six equations. The replay checks each triple's membership in its assigned set, tests all original six square conditions with exact integer roots, checks no case is omitted or assigned twice, and requires every surviving C equal either gA or gB.

| Prime set | Residual six-sets | Selected triples | Modular tests on triples | First coefficient alone | Second coefficient alone | No positive survivor |
|---|---:|---:|---:|---:|---:|---:|
| First six | 317 | 34 | 716,445 | 314 | 3 | 0 |
| First seven | 759 | 89 | 1,956,976 | 582 | 176 | 1 |

Every nonempty result duplicates one of the selected two coefficients. Three distinct coefficients are therefore impossible. The target task still requires an unrestricted six-input witness; it remains open after this proof.

The Python replay launches one Node process per norm triple so the existing balanced-orbit cache is released between checks. No new job is needed to replay a stratum already supplied with identical parameters.