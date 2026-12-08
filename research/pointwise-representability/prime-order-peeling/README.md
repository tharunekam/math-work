# Uniform fixed-input sieve through 9239 via prime-order digit peeling

Session sess-20261208-1450-91c7b2. The fixed input is retained throughout; this does not settle registered H2.

Let P=9239 and let M be the lcm of ord_p(9) over primes 7<=p<=P with p=3 mod 4. The exact integer verifier computes M, the 575 orders, and a lower bound R on the number of surviving residues modulo M. **For any choice of one forbidden residue class modulo each of these orders (or no forbidden class), at least R residues modulo M survive simultaneously.**

## Proof of the combinatorial certificate

Write M as a product of prime powers. A coordinate modulo q^E has digits of base q, assigned in order of increasing significance. A forbidden class modulo m specifies one tuple of the first v_q(m) digits at each q dividing m. The verifier removes a maximal remaining digit (q,e) if fewer than q remaining constraints contain it; it also removes those constraints. Reversing the removal order, when this digit is assigned all other digits of each of its k removed constraints are already assigned. Each constraint forbids at most one digit value; therefore every surviving partial assignment has at least q-k extensions. This conclusion holds even when the forbidden classes are arbitrary and mutually dependent.

At the remaining core, q^E runs over 81,25,7,11,13. First impose the constraints whose moduli are powers of a single prime. For each axis there remain at least L_q=q^E-sum(q^E/m) choices by the union bound. The verifier gives L=(44,18,6,8,13). By CRT the remaining set is a Cartesian product of these axis survivor sets. A mixed constraint of modulus m can cover at most a fraction

    product_{q|m} min(1, q^(E-v_q(m))/L_q)

of this product: the specified residue mod q^v_q(m) occurs in at most q^(E-v_q(m)) points on its axis, and the axis has at least L_q survivors. The sum of these fractions is 1-245/164736, strictly less than one. Thus there are at least ceil(product L_q * 245/164736)=735 surviving core assignments. Restoring the 231 peeled digits yields at least R=735*product(q-k) distinct full-period survivors. The verifier computes all counts and checks the orders by both divisor reduction and direct iteration. A separate forward charge accounting checks that each constraint has been assigned exactly once and each digit budget holds.

## Application to the original restricted offsets

For any n>8*9^(M+1) with 4 not dividing n, use the same parity-compatible coefficients as the earlier sieve: (alpha,beta)=(4,4),(4,1),(1,1) for n=1,2,3 mod 4 respectively. For every b in [2,M+1] and d in [0,8], let r=n-alpha*9^b-beta*25^d. All are positive and 1 mod 4. Since 9^b vanishes modulo 27, beta*25^d (d=0..8) runs through all residues 1 mod 3 modulo 27. If n is not 1 mod 3 all nine d give v_3(r)=0; otherwise two d give r=9 or 18 mod 27, so v_3(r)=2.

For each such d and prime p in the verifier, the bad condition alpha*9^b=n-beta*25^d mod p is either impossible or a single class modulo ord_p(9), because alpha is a unit. The combinatorial certificate gives at least R surviving b in the full-period interval. Distinct pairs give distinct offsets: reducing an equality modulo 81 gives 25^d=25^d' mod 81 (cancel the unit beta); ord_81(25)=27 and d,d' in [0,8], so d=d' and then b=b'. Thus at least 2R distinct positive residuals survive all inert primes through 9239, or 9R if n is not 1 mod 3. If a surviving residual is not a two-square norm, it must have at least two distinct inert prime divisors to odd valuations, each above 9239 (the first two possible primes are 9283 and 9311). This is a necessary obstruction, not a proof of representation.

The full-period bound is extremely large and does not replace the earlier much shorter explicit 42-by-9 sieve. The cutoff improvement is a new finite-prime result, not an effective universal H2 proof. No Lean formalization or stock verdict is claimed. See verify.py and stdout.txt for the exact arithmetic.
