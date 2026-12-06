# Budget-14 nine-defect old-row screen

The conservative hereditary orbit filter (pg-nine-hereditary.md) leaves four representatives, including all descendants of unknown six-subset classes. Run the existing exact residual old-five-row oracle at each representative, with a larger per-class cutoff of 1,000,000 calls. Only mask 802935 (orbit size 52) is feasible for the relaxed old-row problem. The other three orbits, totalling 2808 labelled masks, are excluded without reaching the cutoff. The search uses the same dominance, top-gain and disjoint-support bounds as the earlier budget-13 screen. No old-row unknown remains.

Reproduction: g++ (Debian 14.2.0-19) 14.2.0; `g++ -O3 -std=c++17 nine-screen.cpp -o nine-screen`, exit 0; `timeout 65 ./nine-screen 14 1000000 > nine-screen.stdout`, exit 0. Raw stdout is archived. Executed source Git blob 6adc14fcf0e3a744f350decb196fa852474b7b21, SHA-256 bc9466b33eeea82e3604afb615f5e24fb38bbb4d43ddda89be3c2525ab543e3b; executed stdout blob 77a0cc11246b1b4e637889d21908da6a76519063, SHA-256 efc589fe9c00e6119bf816b156f159c2232ed0c5f981f7cb201c1157fdff797e.

The surviving orbit requires a residual-link exclusion. This is conditional on the native budget-14 bound and the earlier sound screens, not a nine-defect exclusion or a root.
