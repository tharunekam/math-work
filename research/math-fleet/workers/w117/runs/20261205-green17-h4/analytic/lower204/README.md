# Seventeen reds in 204 cells

A 204-cell red–blue coloring avoiding a red three-term arithmetic progression and a blue seventeen-term arithmetic progression contains at least 17 red cells according to the finite census below. This section records a native exhaustive computation. The ordinary Lean proof of this strengthened bound is pending.

The 102-cell lower bound forces eight reds in each half of a hypothetical 204-cell coloring containing at most 16 reds. A half of 102 can be split into two consecutive 51-cell blocks. Each block hits three disjoint 17-cell intervals and contains at least three reds. For an eight-red half, the only possible ordered pairs of block cardinalities are (3,5), (4,4), and (5,3).

`halfjoin.cpp` exhaustively constructs the ordered red subsets of each 51-cell block, enforcing all local progression constraints and then imposing all crossing constraints. The three numbers of remaining patterns are 330, 2,548, and 330. `join204blue.cpp` tests the resulting 3,208 by 3,208 ordered pairs against cross-boundary progressions. All 10,291,264 pairs miss at least one of the 648 cross-boundary 17-term progressions. The cross-boundary red three-term exclusions are redundant for this final calculation.

`audit204.py` independently tests each of the 3,208 stored patterns, then intersects packed sets of permitted right patterns for each left pattern. It exhausts every right-pattern set and obtains zero possible pairs. The compressed inventory expands to 76,509 bytes, SHA-256 `f8ff04d6ff0716e192c60c3a8bdbf73a72f899f7bc072efa02e3f1224a182bbb`. Run from this directory with the commands below.

```sh
c++ -std=c++17 -O3 halfjoin.cpp -o halfjoin
./halfjoin
c++ -std=c++17 -O3 join204blue.cpp -o join204
./join204
python3 -I audit204.py
```

The 204-cell result combined with the prior five-red result for the next 73 positions gives 22 reds in the first 277 cells. The exact original H4 conclusion is still open.
