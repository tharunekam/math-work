# Lower slots and orbit assembly

`flex.py` accepts arbitrary lists of missing incoming and outgoing slots. There must be one more incoming slot, each slot must be free in its frozen direction, and the current C++ matching search supports at most 63 assignable edges. The default start phase places every named low slot below every frozen endpoint. Use `--start` to select a smaller phase if all slots are still available. Each result is independently checked via the finite directed graph and exact rational edge sum.

A test with incoming slots 5,9,15 and outgoing slots 2,4 produced three distinct valid forests at each of the eight phases t=30,…,37. Repeating the original seven-slot calls with the generalized C++ code reproduced all original 128 forests byte-for-byte.

```sh
g++ -O3 -std=c++20 search.cpp -o search
python flex.py --incoming 5,9,15 --outgoing 2,4 --start 30 --output menu.json
```

`assemble_orbits.py` takes one actual high witness with keys C, source, sink, edges, and one flexible menu or the original `certificates.json`. In a high edge, a nonnegative integer is an inward high offset, while a negative integer is a fixed low vertex with that absolute value. The assembler joins each lower option with the actual finite packets, directly checks Hamiltonicity of the resulting list and verifies both the original rational expression and the entire symbolic high-pole table. It tries each of the six bulk orientations at each of the eight phases. When all 48 checks succeed, it emits a Lean source with 48 explicit `RawOrbit` records and their verification goals. If an orientation has no covering lower forest in the supplied menu, the program lists its t,m,n. Those missing phases can then be searched with a larger `--limit` or additional `--seed` runs. The script's normal CLI always verifies costs.

```sh
python assemble_orbits.py --high upper.json --low menu.json --lean OrbitRecords.lean
```

The first possible orbit window uses m=2 and begins at n=C+t₀+16, where t₀ is the smallest supplied phase. A larger m can be selected using `--min-m`. A real high witness remains a prerequisite for this compilation stage. Incidence-only round-trip tests of the assembler recovered the full original vertex list in 128 synthetic upper completions.
