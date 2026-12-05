# Three distinct integral inputs on a rational chord

Let 0<a<b<c be integers. A rational line through three distinct positive integer abscissas u<v<w on y²=(1+ax)(1+bx)(1+cx) imposes the following necessary identity. Write A=abc, B=ab+ac+bc, C=a+b+c, S=u+v+w, T=uv+uw+vw and P=uvw. Comparing coefficients of the cubic minus the square of the line gives

    (C−AT)² = 4(B+AS)(1+AP).
    C²−4B = A [4S+2CT+4BP+A(4SP−T²)].

In particular (C²−4B)/A is an integer. Reducing modulo each coefficient gives c | (a−b)² and its two permutations. The line may have either sign at each point. The kernel proof clears rational denominators at all three roots.

For fixed a,b,u,v,w the same identity is a quadratic in c, with discriminant

    16ab(1+au)(1+av)(1+aw)(1+bu)(1+bv)(1+bw).

Any integral root makes this discriminant a square. On the entire box 1≤a<b≤32768 and 1≤u<v<w≤70 there are 741 exact square discriminants. No corresponding root c>b is an integer, with c unrestricted. The search assigns an XOR fingerprint to each prime factor having odd valuation. Equal square classes always receive the same fingerprint. Exact integer square roots remove possible hash collisions. A direct enumeration of signed points on a small box verifies the procedure. Positive controls recover the repeated-root tangent family for each of the first 100 parameters.

## Reproduction

With the upstream Lean 4.33.1 toolchain and a C++17 compiler, run

    lean -o Chords.olean Chords.lean
    c++ -O3 -std=c++17 collisions.cpp -o collisions
    ./collisions 32768 70 > larger.tsv 2> larger.log
    python solve.py larger.tsv
    python check.py

These restrictions concern three collinear points. Six arbitrary integral inputs need not include such a triple.
