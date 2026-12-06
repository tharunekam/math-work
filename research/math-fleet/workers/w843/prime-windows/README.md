# Integer prime windows and von Mangoldt mass

The three assumptions in this directory are explicit. The real prime-window hypothesis supplies primes in every sufficiently large interval of length `x^(1/2+ε)` for each positive ε. Specializing ε to 1/40 or 1/8 and raising to a natural power proves the respective 21/40 and 5/8 integer bounds. The latter uses coefficient one. If a gap has `(p−s)^b ≤ s^a`, then every length `y` with `s^a ≤ y^b` contains that prime after `s`. It is coprime to every primorial with cutoff at most `s`.

The second route takes the strict real Schoenfeld bound for Chebyshev’s ψ. The estimate log² x = o(x^(1/16)) gives `|ψ(x)−x| ≤ x^(9/16)` eventually. For integral `n`, put `t=n^(1/16)` and `h=⌊t^10⌋`. Then `h^8 ≤ n^5`. Once `t≥6`, the start error is at most `t^9` and the end error at most `2t^9`, since `n+h≤2n`. Also `h>t^10−1≥6t^9−1`. Therefore `ψ(n+h)−ψ(n)>t^9`; raising to the sixteenth power gives the exact registered strict inequality with right side `n^9`.

The provider record names the immutable original theorem declarations and their own verification logs. The worker sources never import those external declarations. The pinned checker compiles the exact four canonical ancestors and audits eight explicitly conditional lemmas. The existing stock theorem at the 21/40 path has an open competing PR, as recorded in the accompanying inventory.
