# Integral square inputs in two four-point polynomial families

For Sadowski's polynomial family let z=k², b=z+2 and c=(z+1)(z³+3z²+2z−1). For Andrašek's family let b=z²−3z+1 and c=z³−7z²+13z−3. Both have first coefficient 1. The four known inputs for each come from the July 6 and July 9 updates by Andrej Dujella to [MathOverflow 511399](https://mathoverflow.net/questions/511399). The computations below use k≥3.

## A bound valid for every parameter

If x≥3 and (1+bx)(1+cx) is an integer square, then k²<2x for Sadowski's family and k²<3x for Andrašek's. In particular the same bounds hold for every full square input with 1+x square. For positive x with 1+x square, x≥3 holds automatically.

Write N=(1+bx)(1+cx). For Sadowski put

    U=8x²z³+(24x²+4x)z²+(16x²+4x−1)z−4x²+1.

When z≥2x the strict inequalities U²<64x²zN<(U+1)² hold. Were N=y², the middle would be the integer square (8xky)². For Andrašek put

    V=2xz³−10xz²+(10x+1)z+x−1.

When z≥3x, V²<4zN<(V+1)², leading to the same contradiction. To prove each strict inequality expand its difference minus one in the two variables x−3 and z−2x or z−3x. All coefficients are nonnegative integers. Tight.lean includes the four finite coefficient matrices, checks each polynomial identity and proves both strict bounds.

## Computation

For each family and each 1≤x≤8192, the complete rectangle 3≤k≤2,000,000 has 16,383,983,616 pairs. All 103 in-box Sadowski marks and all 191 Andrašek marks matched the published formulas. There were zero additional inputs.

Then let x=m²−1 for all 2≤m≤100,000. The universal bound restricts k with no user-chosen parameter cutoff. Testing all allowable k recovers exactly 627 published Sadowski marks and 99,998 Andrašek marks. Every square-first mark through x=9,999,999,999 is accounted for across both infinite parameter families. The modular sieves retain every square by construction and every survivor is checked via an unbounded integer square root.

## Reproduction

    c++ -O3 -std=c++17 -DFAMILY=1 scan.cpp -o sad
    ./sad 1 8192 2000000 > sad8192.tsv
    python exact.py 1 2000000 8192 sad8192.tsv
    c++ -O3 -std=c++17 -DFAMILY=1 square_scan.cpp -o sad-square
    ./sad-square 100000 | python square_exact.py 1 100000

Use FAMILY=2 and pass 2 to the Python checker to repeat the Andrašek runs. The rectangle and square-first checks search for a fifth and sixth input. The six-input existence statement remains open.
