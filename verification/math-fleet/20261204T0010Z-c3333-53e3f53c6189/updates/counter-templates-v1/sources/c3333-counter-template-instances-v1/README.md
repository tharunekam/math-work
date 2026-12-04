# Incidence of the two counter templates

The proposed Lean module proves the same conservation equation for every signed substitution of the 63-gate area template and the 46-gate axis template. In each case, an assignment satisfying the substituted adder clauses has equal boundary and weighted terminal values. Each input position has its own abstract wire. The substitution can choose a negative literal, reuse the same literal at several positions, or assign different signs to the same variable.

## Finite certificates

For a gate of weight `w`, the left list contains `w` copies of its sum and `2w` copies of its carry. The right list contains `w` copies of its ordered input list. The left list starts with every boundary occurrence, and the right starts with bit `i` repeated `2^i` times. Both sides have length 640 for area and 385 for axis. To establish a permutation, the source partitions each list with the same eight-level tree of numeric cuts and checks equality of the resulting lists. A structural proof shows that partitioning permutes its input. The two closed equalities and the length statement use ordinary kernel decisions. The source retains the compiler's default options.

The two concrete template permutations are checked before substitution. A separate structural lemma commutes literal mapping with weighted copies, gate inputs, gate outputs and ledger concatenation. `List.Perm.map` then transports each finite certificate through any literal function. The two conservation endpoints apply the accepted `incidence_conserves` theorem to the substituted ledger and its assembled gates. The imported generic theorem passed in run 47301375711, with six modules and 56 declarations.

## Tables and scope

The frozen JSON uses `-j` for boundary position `j` and `+k` for the `k`-th allocated auxiliary. The Lean data uses positive ordinal `j` for that boundary occurrence and `arity+k` for that auxiliary. Boolean polarity belongs to the substituted literal. `render_tables.py` verifies that the frozen JSON reproduces the entire Lean data section. `verify_rendered.py` separately parses the resulting gate lists, boundary order and terminal weights. It checks the two finite occurrence permutations and compares the images of the rendered gate order with the saved ordered-gate digests for all four area and sixteen signed-axis slots.

The hypothesis of each endpoint concerns the Lean gate assembly. A proof for a saved slot must also relate this assembly and its terminal conditions to that slot’s exact DIMACS rows. The six new declarations await a hosted kernel check. No runtime or resource measurement has been taken for the two closed partition comparisons.
