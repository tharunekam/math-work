# The registered four-uniform density at forbidden order five

The verified finite construction proves 11·binom(n,4) ≤ 16·ex(n,K⁴₅) for every n. Consequently 11/16 ≤ d(5,4). This is a formal proof of Giraud's classical lower bound. A fair bit labels each vertex and each unordered pair. For any five vertices, one quartet is missing. Exactly 320 of the 1,024 quartet patterns are missing, and averaging gives the integral inequality. See [Sidorenko, section 2](https://arxiv.org/abs/2009.12955).

Both GiraudLabels and GiraudDensity compiled with warnings as errors in Lean 4.33.1. Their genuine exit-zero stdout and immutable inputs are recorded in verification/giraud-density-source-kernel.json. The local pattern counts also have the separate transitive-axiom receipt in verification/giraud-local-kernel.json. A fresh independent final-exports readback for the two ambient modules remains pending after the local verifier session exited.
