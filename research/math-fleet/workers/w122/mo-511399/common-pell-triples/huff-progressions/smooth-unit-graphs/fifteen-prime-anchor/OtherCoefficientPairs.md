# Three supported inputs on three further coefficient pairs

Let a supported height x be a positive integer for which both 1+ax and 1+bx have all their prime factors at most 47. The following list exhausts the coefficients c>b with at least three supported inputs at which (1+ax)(1+bx)(1+cx) is a square. Both c and x are unrestricted.

| (a,b) | c | Supported inputs | All positive integral inputs |
|:---|---:|:---|:---|
| (5,24) | None | | |
| (3,19) | 7858099 | 8, 101, 161 | 8, 101, 161, 97921, 137861 |
| (1,55) | 276 | 4, 8, 17, 89 | 4, 8, 17, 89, 4870844 |
| (1,55) | 13366 | 8, 242, 36503 | 8, 242, 36503 |
| (1,55) | 204686 | 1, 120, 11231 | 1, 120, 11231 |

Consequently, for each of these three pairs, any six positive inputs must include at least four distinct x with a prime of size at least 53 dividing (1+ax)(1+bx). The known Petričević model (5,24,3749) has precisely the supported heights 1 and 7. The (3,19,7858099) and (1,55,276) models recover their known five unrestricted inputs; their full ordinates are saved in the receipt.

## Reduction to a finite table

Set Δ=b−a and z=a(1+bx)/Δ. Then 1+z=b(1+ax)/Δ. For the three pairs in the theorem a,b and Δ have all prime divisors at most 47. Hence the support condition is equivalent to z,1+z having prime factors at most 47 in their reduced numerators and denominators. With z=p/q in lowest terms, q divides Δ, and

```math
x=\frac{p\Delta-aq}{abq}.
```

The denominator q is at most 54 here. Rafael von Känel and Benjamin Matschke's complete table of positive coprime S-unit additions for the first fifteen primes gives every possibility for (p,q,p+q). We use the earlier projection onto all additions with smaller summand at most 63. The verifier tries both orders of the two summands, imposes q|Δ and the exact positive integral quotient above, then factors the two original inputs. This yields 87 supported heights for (5,24), 237 for (3,19), and 247 for (1,55). [Source table](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47.txt)

Each supported height h supplies its squarefree multiplier d_h. The unknown coefficient satisfies 1+ch=d_h y² for every selected h. Testing every three-element subset by simultaneous congruences, and then by the generalized Pell equations, gives the following counts. Each new system is tested directly.

| (a,b) | Three-height frontier | Further local exclusions | New norm systems | Principal-cycle certificates |
|:---|---:|---:|---:|---:|
| (5,24) | 1492 | 11 | 1481 | 2 |
| (3,19) | 1660 | 212 | 1448 | 8 |
| (1,55) | 2430 | 120 | 2310 | 1 |

The 11 principal-cycle certificates use the complete signed convergent and modular matrix proof of the preceding paper. The remaining 5,228 systems are closed by the original two-field exponent sieve with the recorded finite prime and exponent parameters. After restoring the gcd of each height triple, substitute every candidate in the three original equations. Finally use the separate fixed-model norm cover to determine all positive inputs on every recovered model. [Principal-cycle proof](UnanchoredThree.md)

Run `node verify-other-coefficient-pairs.mjs --all` for the complete calculation, or `--projection` for the finite support reconstruction, all candidate coefficients, and the complete fixed fibers. [Exact field and model records](other-coefficient-pairs.json)

## A fixed fiber of the quarter-integral Sadowski family

The rational parameter v=−108/145 gives t=(v²−6v−8)/(8+10v−v²)=3911/4 and |u|=22483/4 in the quarter-integral Pell orbit. Its coefficients (1,12t+7,12t²+19t+8) equal (1,11740,11490526), and the two inherited integers are 4t+1 and (21t+13+3|u|)/2. [Parameter classification](../../../sadowski-unrestricted-rational-parameters/README.md)

A separate unrestricted calculation on this fixed model has exactly two positive inputs. They give (x,y)=(3912,89878906117) and (18704,939544499655). The four square-class computations each close at every height. The verification entry point reruns this independent control. [Four-class receipt](quarter-pell-first-fiber.json)
