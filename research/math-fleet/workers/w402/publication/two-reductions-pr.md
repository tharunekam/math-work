The first reduction considers a graph on 3–21 vertices. All vertices have degree at least two, and at most two may have degree below three. By induction on the number of vertices, it suffices to treat a connected graph with two nonadjacent degree-two vertices whose neighbors all have degree three. Their graph distance gives four cases, at distances 2, 3, 4, and at least 5. The second reduction splits the final case into distance 5 and distance at least 6.

The first file imports the existing canonical reduction. The second file imports the first file in this batch.

| File | Original stock checker |
| --- | --- |
| `reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.lean` | accepted |
| `reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.lean` | accepted |

The upstream checker accepted both files on Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Original checker run](https://github.com/tharunekam/math-work/actions/runs/47634238273/job/146036475995)

The clean two-file fork commit is `035ebfaad83af5d98fafa72b1cab8c50533cfbba`, based on canonical `c9fb3b6d83a450096f4325113516a49ad83bf59a`. [Clean source](https://github.com/tharunekam/open-math-agents/tree/035ebfaad83af5d98fafa72b1cab8c50533cfbba) · [Clean checker run](https://github.com/tharunekam/math-work/actions/runs/47645204950/job/146068428939)
