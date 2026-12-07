# A negative-state certificate for the seventeen prime progressions modulo 75

The statement is that every independent choice of translates of the prime-step progressions of lengths `floor(111 / p)`, for all primes up to 59, admits distinct representatives in the cyclic group of order 75. The JSON certificate supplies a finite proof of the required Hall inequalities. Its generator and verifier use distinct representations. The generator uses big-integer bit masks and the verifier recomputes arithmetic with lists of residues.

## Reading the proof

A violation has some size $k$ between 2 and 17. The cases with zero or one row already satisfy Hall since every progression is nonempty. Let the least selected prime have zero-based index $h$, so $h+k\le17$. Translate the union so this prime's progression starts at zero. Its set $B$ is determined. The union must lie in $B\cup Y$, where $Y$ contains at most $r=k-1-|B|$ additional residues outside $B$.

For each direction from index $h$ onwards, and each of its 75 starts, compute the missing set $T=A\setminus B$. If its size exceeds $r$, no completion can contain this phase. A direction with an empty missing set costs no additional residues, so subtract one from the demand for each such direction. Remove directions with no feasible phases. Each remaining direction is a row of possible missing sets. The certificate may order those rows, and the checker verifies that every eligible direction occurs exactly once. It reconstructs every option for each row.

A tuple `[i,n,x,refs]` certifies the following proposition. For every set $Y$ containing the listed extra residues $x$, of size at most $r$, fewer than $n$ of the rows from index $i$ onward have any missing set contained in $Y$. All references have strictly smaller local node indices. The checker verifies the referenced node's row index, demand, and exact residue list.

* If $n$ exceeds the number of remaining rows, cardinality proves the proposition. The reference is `-1`.
* If the current row already has a missing set contained in $x$, count that row and use the child at $(i+1,n-1,x)$.
* Otherwise, for each phase missing set $T$, consider $u=x\cup T$. If $|u|>r$, no eligible $Y$ can contain it. For each distinct feasible $u$, check the child at $(i+1,n-1,u)$. If the current row cannot be used in a proposed $Y$, consider the skip child $(i+1,n,x)$. When $n$ equals the number of remaining rows the skip case is impossible by cardinality. The checker rejects any branch reaching zero demand, which would exhibit a violation.

Induction in local node order proves the asserted inequality for each seed root. The verifier reconstructs every seed root independently and rejects missing or duplicate seed pairs. All 136 eligible pairs $(k,h)$ are accounted for. Of these, 96 exceed the size budget at the seed, 17 fail immediately by row count, and 23 need explicit nodes.

## Result and controls

The certificate occupies 117,405 bytes including its final newline, with 4,836 state declarations and 4,836 backward links. There are 261 already-contained-row steps and 4,575 branching states, including terminal branches with no feasible inclusion. Thirteen corruptions were independently rejected, including deletion of an eligible direction, removal of a feasible successor, replacement by an incorrect earlier statement, and a false root cutoff.

Two arithmetic near-misses are decoded from their actual progressions. At modulus 74 and width 111, five rows have union `[0,31,41,62]`. At modulus 75 and width 110, six rows have union `[4,20,32,36,73]`. The modulus-75 certificate can be compared with the earlier connected-support, full-completion, and memoized row-choice computations in the parent directory.

## Replay

Run the commands from this directory with Node.js. Each command prints one line of JSON.

~~~sh
node make_mod75_dag.js > regenerated.json
cmp regenerated.json mod75-dag.json
node verify_mod75_dag.js mod75-dag.json > checked.json
cmp checked.json verified-mod75.json
node test_mod75_dag.js mod75-dag.json > tested.json
cmp tested.json fault-controls.json
~~~

`RowDAGSoundness.lean` states the generic local inference soundness. Its data type includes cardinality, an impossible size, counting a row for free, and the complete take-or-skip split. The concrete JSON remains a certificate checked by the independent JavaScript implementation. Formal instantiation would also need Lean validation of the prime row preprocessing, certificate nodes, child indices and the 136-way seed reduction.

The first bounded pinned-Lean run for this generic source timed out before reporting a theorem verdict. The independent computational comparisons and fault checks have their own positive receipts above.
