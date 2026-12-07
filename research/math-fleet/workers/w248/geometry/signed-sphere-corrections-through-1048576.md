# Entire signed-to-projective coefficient corrections up to level 1,048,576

For n=2^17,2^18,2^19,2^20 the exact first circular exponent admitting a rotating projective spelling of T^a at length <=a is respectively 80,85,90,95. Therefore the **entire original signed** sphere polynomial at each of these true moduli is

    P_n(z) = 2 H_n(z) - 1 - 2z - z^2 + 2 z^a + 2 z^(a+1),

where H_n uses the three projective marks in the quotient by +/-I. At the largest level, every signed coefficient in degree at least three is twice its projective counterpart except in degrees 95 and 96, which each carry an additional two matrices. This exact relation leaves the issue of global unimodality open.

| Modulus | a | Integral determinant-one candidates tested at a-1 |
| ---: | ---: | ---: |
| 131072 | 80 | 1,209,717 |
| 262144 | 85 | 2,962,214 |
| 524288 | 90 | 7,394,677 |
| 1048576 | 95 | 18,196,776 |

These extend the seven smaller analogous computations in 2eec2e2a702992f567408818cd975f0cd4bb0b0c, whose proof gives the global relation from the immediately preceding no-rotation certificate and a single actual integral witness at a. The four consecutive increments of five are finite results. An eventual law for all powers of two is unproved.

For larger n the new verifier 043a84dee47ee174aaa65ec8bbec90a935d844ab solves each prime-power condition by exact Hensel lifting. At a prime p start from all roots of f(x)=x^2-nVx-V modulo p. From a root modulo q=p^j solve the linear congruence f'(x)t=-f(x)/q modulo p to enumerate exactly its roots x+qt modulo pq, including all p lifts in the singular soluble case. Chinese remaindering then gives every first diagonal coordinate at the stated lower-left entry and trace. The older full-residue-table and new prime-power solvers agree in tested candidate counts and minimum lengths on six independent small and medium cases. Reduction before quadratic multiplication keeps all modular operations within exactly representable integer range at the four listed scales. The positive witnesses in the raw files have determinant one verified with arbitrary-precision integers.

Run `node geometry/verify-large-dyadic-first-tie.mjs 1048576`, or substitute any of the other three moduli. The raw files under geometry/borel-census/large-dyadic-ties preserve both the exhaustive absence at a-1 and the integral positive witness at a. Original per-modulus receipts are 77cef5396595257c640489d88548546bcf23c68e, fb2f35c22c32016e0dfd058e3e7ffe8666731fd7, 0d02e08d675a7e20917554b5a30219ff6dff94ba, and e0f75ab7f40db1b75fc444f6b45b63aa64ee8ae2.
