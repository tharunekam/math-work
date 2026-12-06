# Erdős 159 degree rescaling

The file formalizes a conditional implication from the existing hypothesis
`OMA.R_Erdos159_erdos_159_R2.H1` to the exact upstream theorem type.
In a triangle-free graph the neighbors of each vertex form an independent set.
If the graph has no independent set of size `n`, every degree is below `n`.
Applying H1 with clique parameter `2*n` makes the degree condition automatic.
This replaces the coefficient `A` with `max 1 (A * 2 ^ (2 - ε))` and preserves
the exponent in the triangle-free estimate. The registered theorem `R2.main`
then supplies the implication to the root. H1 is an explicit argument.

| Dependency | Revision or digest |
| --- | --- |
| Lean | v4.33.1 |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| open-math-agents main inspected | `759dc04327bb6070792d5a507e4486d543b44071` |
| `reductions/Erdos159.erdos_159.R2.lean` Git blob | `3906117d868dddcc21a32ef3fc05fa39717f7ca5` |
| Reduction source SHA-256 | `71faddbaa6ac6190a420efbac0b76c1413de786de76e1b38b00228f951769cae` |

Use a clean Formal Conjectures checkout at the revision above, with its pinned
Mathlib cache. The registered reduction imports only
`FormalConjectures.ErdosProblems.«159»`. The upstream checker configures the
following entry in that checkout's `lakefile.toml` when staging accepted reductions.

```toml
[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
```

Copy the pinned reduction into
`OMAReductions/R_Erdos159_erdos_159_R2.lean` and the research helper into
`Erdos159DegreeRescale.lean` at the checkout root. Run these commands there.

```sh
echo '71faddbaa6ac6190a420efbac0b76c1413de786de76e1b38b00228f951769cae  OMAReductions/R_Erdos159_erdos_159_R2.lean' | sha256sum --check
lake build OMAReductions.R_Erdos159_erdos_159_R2
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Erdos159DegreeRescale.lean
```

The helper requests four named axiom reports. A clean verification receipt records
the helper source hash, commands, toolchain and output, including the axiom
report for `Erdos159DegreeRescale.root_of_degree_capped`. The standard allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.
