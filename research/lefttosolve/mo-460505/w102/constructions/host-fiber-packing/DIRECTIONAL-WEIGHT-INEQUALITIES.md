# Direction-sensitive affine-fiber packing

Conditional regular F3^7 translation model of MO 460505, v=2187, k=3, m=27. Use the 112 short cap and 109 hosts in EXTENSION-112.md and CAP-SECTIONS.md (both on W102). Every host has four short directions forming a quadrangle and nine nonshort directions, each nonshort in a unique host. For each short s its host degree is d(s)=1+3w(s), with nonnegative integral w and sum w=108. Distinct hosts meet in at most one projective point, necessarily short. No assumption on the linear automorphism group. This is not the registered theorem.

Fix a host H and write W for its four weights' sum. For a subset A of m of its four short directions let a be their weight sum. Each of the 3w(s) other hosts through s has a two-dimensional image in V/H, and contributes an affine line in each of the four projective fibers above this quotient line. The line has direction s in H, and in exactly three of these fibers it contains one exterior short; in the fourth it contains none. Indeed the host has exactly three shorts outside H and two shorts in the same fiber would be collinear with s, contrary to the cap condition.

There are 40 projective fibers above V/H. Normalize the directions of H to e1,e2,e3,(1,1,1). Each fiber is an affine AG(3,3) of 27 points. Write t for the actual short count in a fiber, b,n for the number of selected A-direction lines containing respectively one or zero shorts, and bb,nn for the corresponding complement counts. Write o for the number of short points lying on at least two selected lines. Selected lines are distinct and may meet only at shorts, by the host-intersection rule. All four short frame directions are forbidden differences between distinct fiber short points. The finite local inequalities are:

m=1: b <= t.
m=2: 5b+3bb+2n+nn <= 18+3t+2o.
m=3: 5b+3bb+3n+nn <= 27+2t+o.

The attached independent enumerators prove these exact inequalities. Python enumerates every affine cap by monotone point recursion and reduces by the 48 frame-preserving linear maps and 27 translations; its 15 representatives' line selections cover every original pair (cap, selected lines). It records every m-subset of directions, so no loss due to direction permutations. C++ independently enumerates all 2,404 caps without any symmetry quotient and every compatible line subset by increasing line index. The cap counts by size 0..6 are 1,27,243,864,1080,162,27. Selection nodes: 1,059,592 (Python) and 173,459,945 (C++). Both tables have identical bytes, sizes 3086,3701,3086 for m=1,2,3. Exact minimum slacks are 0,0,0 and equality profile counts 353,13,21. No numerical optimizer is used in checking these inequalities.

The fiber sums are sum(t)=108, sum(b)=9a, sum(n)=3a, sum(bb)=9(W-a), sum(nn)=3(W-a). A short counted in o belongs to at least two distinct hosts, so its weight is at least one; hence sum(o)<=108-W. Summing the three local inequalities gives w(s)<=12 and the global constraints

21a+32W <= 1260 for every pair of directions;
24a+31W <= 1404 for every triple of directions.

For W=26 they force every weight at least two, every pair sum at most 20, and only 49 unordered profiles remain (not a sufficiency claim). These strengthen the preceding host weight bound of 26.

Replay from this directory in a clean temporary folder with Python 3 and C++17:
    python3 directional-profile.py
    g++ -std=c++17 -O3 directional-profile.cpp -o directional-profile
    ./directional-profile
Then run the following exact Python check:
    from pathlib import Path
    from itertools import combinations_with_replacement
    for m, expected in ((1,3086),(2,3701),(3,3086)):
        a=Path(f'directional-m{m}.tsv').read_bytes()
        assert a==Path(f'directional-py-m{m}.tsv').read_bytes()
        rows=[tuple(map(int,l.split())) for l in a.decode().splitlines()]
        assert len(rows)==len(set(rows))==expected
        if m==2:
            slacks=[18+3*t+2*o-(5*b+3*bb+2*n+nn) for t,b,n,bb,nn,o in rows]
        elif m==3:
            slacks=[27+2*t+o-(5*b+3*bb+3*n+nn) for t,b,n,bb,nn,o in rows]
        else:
            slacks=[t-b for t,b,n,bb,nn,o in rows]
        assert min(slacks)==0
        assert slacks.count(0)=={1:353,2:13,3:21}[m]
    assert len([w for w in combinations_with_replacement(range(2,13),4) if sum(w)==26 and sum(w[-2:])<=20])==49

Source Git blobs of the executed files:
- directional-profile.py: 229db865ab675ac8c0f80924d59e326e8c3d8cee
- directional-profile.cpp: cf56ecac64b08d0d87e650fa3c675840a41a4078

Both local runs and exact check completed; these are finite arithmetic computations and a conditional mathematical deduction, not Lean kernel receipts.
