# A simultaneous mixed-period obstruction for the 41 and 107 characteristics

Allow arbitrarily many regular Fibonacci prime characteristics, the two exceptional primes 41 and 107, and a third prime p with normalized period d_p=T_p/gcd(T_p,6) divisible by 15. There is a periodic set of inputs on which these characteristics cannot cover all admissible shifts, simultaneously for every such p and every choice of its forbidden residue. The certified fractions are 116495911/116540655 among even inputs and 116460564/116540655 among odd inputs. Averaging the parities gives 232956475/233081310 (>99.94%).

## Intersection bound over finite fields

The prime p is different from 2, 3 and 5. Work over an algebraic closure of its residue field. The even-index Binet shift equation has the Laurent form

    A X + B/X + C Y + D/Y = c,  AB/(CD) = −5,

with all four coefficients invertible. Here the original parameters are powers of a Fibonacci eigenvalue α, with X=α^s and Y=α^(2t) before coordinate normalizations. After rescaling Y and the equation, arrange CD=1. The curve is geometrically irreducible for every c. Indeed the quadratic equation in Y over k(X) has, up to a square monomial, discriminant equal to the product of two quadratics with constant term B and distinct linear coefficients differing by 4. They have no common root. For their product to be a square each quadratic would need a double root, forcing simultaneously (c+2)^2=4AB and (c−2)^2=4AB. Since the characteristic is odd, this would imply c=0 and AB=1. The fixed ratio −5 is different from 1 at p≥7. The quadratic is primitive over the Laurent coefficient ring, proving the assertion.

Fix the input phase, the full dyadic coordinate and all primary coordinates other than 3 and 5. Two ternary index pairs which differ in at least one first ternary digit give two distinct multiplicative translates of this curve in the quinary variables X,Y. To see the distinctness, write the ternary coordinate multipliers as (u_1,v_1) and (u_2,v_2). They belong to 3-power-order subgroups. The factor between the two X multipliers, or between the two Y multipliers, is nontrivial when the corresponding indices differ modulo 3, since 3 divides the true period after removing gcd(T,12), and 2 is invertible on the 3-primary component. This argument applies to any lifts of two different first-digit pairs, including lifts required by arbitrarily high regular periods.

If v_1=v_2, subtracting the two equations leaves a nonzero equation of degree at most two in X after clearing X^-1. There are at most two possible Y for each X. If v_1≠v_2, their ratio is not −1, since its order is a power of 3. The two linear equations in Y and Y^-1 have an invertible coefficient matrix. Solving them gives Laurent polynomials of degrees from −1 through 1 in X for Y and Y^-1. Their product minus 1 has degrees from −2 through 2. It is not identically zero, because otherwise it gives a rational root over k(X) of the irreducible first equation. Thus there are again at most four common points. Higher powers of 3 or 5 in the periods do not change this bound.

## Application to covering residues

On one surviving binary label, if at least two ternary first-digit pairs survive regular restrictions outside the 107 stripe and at least five quinary first-digit pairs survive outside the 41 stripe, choose lifts independently from the two primary survivor sets. Distinct quinary first-digit pairs give distinct (X,Y) by the same primary-order argument at 5. Covering all shift pairs would require the same five quinary points to lie on both of the distinct ternary translates, contradicting the intersection bound. Other primary coordinates can be fixed to any of their regular survivors. This argument still holds for a finite background of arbitrarily large true periods.

The binary label and the two projected support sizes are certified by the machinery and input files of THEOREM.md in this directory. In each of 64 binary labels on each parity, remove its actual 107 ternary stripe and its actual 41 quinary stripe intersected with the 5/11-compatible mask. Keep the label if the counts still guarantee at least two and five respectively. For each of the 41·107·55 residue assignments and 483 binary signatures, the first test upper bounds the available mass in discarded labels using just the three low residues and compares with the proved full-signature density. If needed, the second test verifies positive residual mass in the kept labels using the eight-field lower floor 584 or 580. Any accepted class is independent of p.

| Input parity | Distinct discarded-label masks | Certified by first test | Certified after second test | Total classes |
| --- | ---: | ---: | ---: | ---: |
| Even | 862 | 116248463 | 116495911 | 116540655 |
| Odd | 403 | 116267044 | 116460564 | 116540655 |

The seven moduli 2,3,7,23,41,107,55 are pairwise coprime. Each class therefore has equal natural density, giving the fractions above. The remaining classes are unresolved by this criterion.

## Replay

After running prepare.py as in THEOREM.md, compile and run the independent native implementation:

```sh
cc -O2 -std=c11 -mpopcnt mixed-curves.c -o mixed-curves
./mixed-curves triple-bounds.txt mod55-supports.txt
```

The C program reconstructs all phase masks and fine Fibonacci residues, groups identical masks by sorting machine words, and computes both counts directly. An independent V8 implementation using paired 32-bit masks gave the same ten integers.
