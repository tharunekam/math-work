# Exact exclusion of the (β,γ)=(1,0) normal form

Use the mathematical reduction in [../RANK-TWO-QUOTIENT-NORMAL-FORMS.md](../RANK-TWO-QUOTIENT-NORMAL-FORMS.md) (e3cf9e0d88a358f1655fe5a90812c010d49bd65a). This excludes one of the four normal forms of a nine-element pointwise stabilizer with a two-dimensional common quotient kernel. It is independent of the Bose search and not a proof of the registered existential statement.

There are 108 orbits outside the common five-dimensional kernel of the squared nilpotent parts; each has nine points. A short cap of the required 112 points needs 12 such orbits and four fixed points in H. For each normal form, we ignore the four fixed points for a safe relaxation. A subset of orbit indices is forbidden exactly when its union contains a collinear triple. Every projective line through distinct x,y has the four points x,y,x+y,x−y, up to sign.

The first exhaustive program (search.cpp) uses integer ternary labels, expands the displayed orbit formula, and builds forbidden singletons, pairs, and triples by checking all pairs of points and both possible third directions. It recursively partitions the remaining candidates by inclusion/exclusion, using only a greedy cover of pairwise-conflicting cliques and the remaining-cardinality bound to prune. Its node safety limit is 20,000,000 and the (1,0) run finished normally at 14,573,133 nodes, not at the limit. Other normal forms had positive witnesses for the relaxation.

The independent program (independent.cpp) directly expands the group action on representatives, represents vectors by tuples with first-nonzero sign normalization, and enumerates all 99,463 projective lines exactly once, using their two least points. It enumerates all triples in each line, including lines partly outside the orbit domain. It finds the same 432 forbidden pairs and 19,692 triples for (1,0). It uses simple increasing-index enumeration, with only the remaining-cardinality bound.

Its anchor at orbit zero is justified as follows. For γ=0, maps (h,r,u,t)→(qh,r,qu,qt) for q∈F9* centralize the action, including its β term. They move any projective t direction to the chart t=1. Maps (h,r,u,t)→(h+F(t),r+f(t),u,t), with F:F9→F9 and f:F9→F3 linear over F3, also centralize the action. Their arbitrary value at t=1 moves any (c,d,0,1) to (0,0,0,1). These maps thus act transitively on the 108 orbits. Any 12-orbit cap would have a conjugate containing orbit zero. The independent search excludes it without a timeout or node limit.

The other three forms really do admit 112-direction caps with four fixed points, as checked independently in verify.py. That is not a geometry: the 981 nonshort directions must still be partitioned into invariant vector-host orbits and all geometric triangle hulls must agree. The other three forms are not excluded by this cap-only test.

## Exact execution receipt

2026-12-05 UTC, g++ (Debian 14.2.0-19) 14.2.0, Python 3.13.5. Commands, all with exit code zero:

    g++ -O3 -std=c++17 search.cpp -o search
    for b in 0 1; do for g in 0 1; do ./search $b $g; done; done
    g++ -std=c++17 -O3 independent.cpp -o independent
    ./independent
    python verify.py

Unmodified stdout from the unanchored run:
    parameters 0 0 edges 0 432 16776 allowed 108
    target 12 found 1 stopped 0 nodes 1700 witness 0,27,63,73,15,8,10,37,32,39,87,97,
    parameters 0 1 edges 0 432 25524 allowed 108
    target 12 found 1 stopped 0 nodes 6172 witness 0,27,56,87,8,9,17,36,65,96,32,41,
    parameters 1 0 edges 0 432 19692 allowed 108
    target 12 found 0 stopped 0 nodes 14573133 witness 
    parameters 1 1 edges 0 432 25524 allowed 108
    target 12 found 1 stopped 0 nodes 6309 witness 0,27,59,84,7,10,17,37,66,94,35,42,

Independent stdout:
    projective lines 99463 clauses 0 432 19692
    anchored target 12 0 visits 1 93 3654 66249 490950 1238292 971541 79209 0 0 0 0

Source and log SHA-256:
    b062f5dca6e4658d380479a57cd0b21c9d7edf1be120c5b289f3d5d1fa436ce0  independent.cpp
    48b432dc87713b0e559aad9a12e000bc23638e534ce1531630ad19c548188162  search.cpp
    7543853291df978fd38dd62ace4cfa72cf03cb895b747f325c793f9008e4f7a7  verify.py
    9083ea194b2c35481298268957b4d65d7ef72f3781988f716ef1db970ac8aa59  independent.log
    f876d2797639c48d580905f3155ff1c228e3d9bb092e67cdc75533a3e4355230  search.log
    86c4b6fa8281ad6affd8c718435bc0f2fce66eb81090160cb23773ba82b59f1e  verify.log

The three source files' remote Git blobs were independently read back and match the locally executed bytes:
    3f65fcf5453868bdafea976078fa1de700af0739 independent.cpp
    f6c75b31f590b0d68831dbfb339884deed2576bd search.cpp
    a454763dd5ae565c3b9b4b10df8b55cd812e59dc verify.py

No Lean checker has been run on this reduction or finite certificate. No hosted search reservation or other worker assignment has been changed.
