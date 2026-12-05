# A finite chord search with all three coefficients unrestricted

On y²=(1+ax)(1+bx)(1+cx) with distinct positive integers a<b<c, no rational line contains three distinct positive integer abscissas u<v<w with u≤10. This includes arbitrary v and w. Independently, none occurs with w≤110, for arbitrary coefficients. Both conclusions use a proved finite reduction and a replayable exact enumeration.

## Bounds

Set t=1/a, s=1/b, r=1/c, S=u+v+w, T=uv+uw+vw and P=uvw. Divide the chord identity by (abc)². The resulting equality is F(t,s,r)=0, where

    F(t,s,r)=(T−ts−tr−sr)²−4(S+t+s+r)(P+tsr).

On the rational unit cube F strictly decreases in each coordinate. The first term contracts because T≥3 and all reciprocal products lie in [0,1]. The second term strictly increases because P>0. Consequently F(t,0,0)>0, F(t,t,t)<0, F(t,s,0)>0 and F(t,s,s)<0. With H=T²−4SP, the first inequality gives H>0 and a>4P/H. The second gives a finite upper endpoint for a. For each a, the last two bound b, also with finite endpoints, since F(t,0,0)>0. The search uses these strict inequalities via integer polynomial evaluations and binary search. It imposes no numerical upper cutoff on a, b or c.

The same monotonicity gives F(1,1,1)<0. Put U=u+1, V=v+1, W=w+1. Expanding this inequality gives

    (V−U)²W²−2UV(U+V)W+(UV)² < 0.

Expanding at W=V yields V³(V−4U)+2V²(V−3U)(W−V)+(V−U)²(W−V)². Thus V<4U. Dropping the positive constant in the first display also gives (V−U)²W<4UV². Bounding just u therefore bounds v and w. All these monotonicity, polynomial and endpoint inequalities have independent kernel proofs in Bounds.lean.

## Exact results

| Inputs | Possible coefficient pairs after bracketing | Rows surviving local square tests | Exact square discriminants | Integer c>b |
| --- | ---: | ---: | ---: | ---: |
| All u≤10 | 407,090,725 | 1,835 | 1 | 0 |
| All w≤110 | 1,844,819,350 | 6,776 | 0 | 0 |

For u≤10 the sole square discriminant occurs at (u,v,w,a,b)=(5,6,747,2,9). Its two candidate values of c are 1/660485 and 49/5. For each prime the modular sieve preserves zero residues. Every survivor is retested with unbounded integer arithmetic. The exact-rational oracle checks all intervals on a small grid and the modular sieve recovers all 741 positive discriminant controls from the earlier coefficient-box search.

## Coefficient square classes

Every rational chord through three distinct integral marks forces two coefficients to have a square ratio, even when the marks have arbitrary signs. Write k=(C²−4B)/A using the notation in RESULTS.md. This k is integral. For 0<a<b≤c, the integer d=2(a+b)+kab−c satisfies cd=(b−a)² and 0<d<b. Replacing c by d preserves k and the square class of the replaced coordinate. Iteration strictly decreases the coefficient sum until two coordinates agree. The chord theorem and descent are connected directly in LineClass.lean, starting from three points on the line and an arbitrary nonzero line denominator.

## Reproduction

    lean -o Chords.olean Chords.lean
    lean -o Bounds.olean Bounds.lean
    lean -o Vieta.olean Vieta.lean
    LEAN_PATH=. lean -o LineClass.olean LineClass.lean
    c++ -O3 -std=c++17 filter.cpp -o fastfilter
    python enumerate.py 10 smallest | ./fastfilter > min10.tsv
    python solve.py min10.tsv
    python enumerate.py 110 | ./fastfilter > all110.tsv
    python solve.py all110.tsv
    python verify_bounds.py

The Lean declarations prove the mathematical restrictions. The two large finite enumerations run in C++ and Python.
