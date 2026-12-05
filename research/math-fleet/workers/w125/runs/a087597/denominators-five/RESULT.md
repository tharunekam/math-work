# No simultaneous triangular pair on 714 centered lines

Let T(n)=n(n+1)/2 and let D denote the adjacent absolute decimal difference. For every pair of coprime odd integers 0<u<v with 100<v≤225 and 5 dividing v, there is no positive input T(n) such that D(T(n))=T(j) and v(2j+1)=u(2n+1). There is no upper bound on either index.

## Reverse orbits

Put P=u², Q=v² and K(x)=QD(x)−Px. The terminal carry of a solution is (P−Q)/8. If a prefix ends in b and its next digit is a, the carry changes according to K'=10K+Q|a−b|−Pa. Every physical prefix has K≡−Pb modulo 5. Since Q≡25 modulo 50, this gives K'+Pa−25a≡5(5−2P)b modulo 50. The factor 5−2P is a unit modulo ten. Thus each feasible current state permits only one previous digit and hence one previous carry. All prefixes of an accepted word have −Q≤K≤P because crossing either boundary persists under digit appending. The terminal units digit is 3 or 8, as K≡−Pa modulo five.

For each terminal digit, follow the reverse orbit until a state repeats. A positive initial digit b starts a valid word exactly where the previous carry is −Pb. An initial state strictly before the cycle produces a fixed word. Each initial state located on a cycle produces a family obtained by inserting any nonnegative number of copies of that cycle's digit block. These possibilities exhaust the language of finite accepted words. The computation found 714 lines, 1,428 orbits, 553,194 states counted along the separate orbits, 32 fixed words, and 32 families of repeating words. The longest orbit segment had 2,047 distinct states.

## Excluding every exponent

An integer square-root test excludes every fixed word. For a repeating family with cycle width L, the inputs satisfy m(k+1)=10^L m(k)+B for an integer B. Each accepted word satisfies Q(8D(m)+1)=P(8m+1). Coprimality forces z(k)=(8m(k)+1)/Q to be integral. For a true solution it is an odd square. The z sequence follows an integer affine recurrence with the same multiplier 10^L. The certificate gives finite moduli for which the square masks over exponents modulo 2,520 have empty joint intersection. Every mask is periodic for all nonnegative exponents. Consequently every repeating family is excluded.

Run `node verify_714_lines.js`. The verifier constructs each orbit twice, once by the modular inverse and once by enumerating all ten candidate predecessors and checking their carry congruences. It tests square residues both by the normalized affine recurrence and by inserting the actual repeated digit block modulo v² times the test modulus. The latter check includes returning to the initial normalized residue at exponent 2,520. Its integer maxima and zero valid pairs also match two separate Python computations run during development. The computation is an exact, independently replayed mathematical certificate. The broader centered-line predecessor lemma has a separate Lean receipt.
