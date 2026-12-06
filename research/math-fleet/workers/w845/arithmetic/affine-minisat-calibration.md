# Local JavaScript SAT calibration for W845

The JSMiniSolvers distribution embeds MiniSat as asm.js. The solver runs in a JavaScript environment without WebAssembly or a network service. Mark Liffiton wrote the JavaScript wrapper. The distribution credits Niklas Eén and Niklas Sörensson for MiniSat, and Mark Liffiton and Jordyn Maglalang for MiniCard.

| Input | Git blob | SHA-256 |
| --- | --- | --- |
| liffiton/JSMiniSolvers, dist/minisolvers.js | d6df8b692ac51ab184a74c75e7735134305ad04a | ecd55b9a75a4fdf47b9b0bdf44474c30af5ad79ac079030c1adbe3e4ff0b04b6 |
| liffiton/JSMiniSolvers, LICENSE (MIT) | df36fc4965417b9e80647a29c5169d70003055ee | 89c457cc06d523329396d911cc8ecb8a04fe17efe973bbbb9fd825ff9fe1445f |

[Upstream project](https://github.com/liffiton/JSMiniSolvers)

The `MinisatSolver.new_var()` method returns a zero-based variable index. `add_clause` accepts signed, one-based DIMACS literals. After `solve()` returns one, `get_model()` returns an array of zeroes and ones in variable-index order. Call `delete()` after reading the model. The public wrapper exposes no conflict or time budget. Termination of an unfinished run provides no verdict.

The calibration created two variables, added clauses `[1]` and `[-1,2]`, and obtained SAT with model `[1,1]`. An independent finite-affine encoding used the W845 degree-131 sign certificate. With all nine signs frozen up to degree 117, a weighted decision-diagram CNF for extension through 131 used 1,350 selector gates and 5,179 clauses and returned SAT. Freezing up to 119 and asking for 132 used 1,198 gates and 4,587 clauses and returned UNSAT. With frozen degree 109 and target 132 it used 6,381 gates and 24,806 clauses and returned UNSAT. These local negative decisions agree with the independent complete affine-search certificate. The uncontrolled SAT run does not emit a formal proof object.

For each output degree, binary variable x selects the negative sign. With fixed contribution c and signed affine weights a_i, the output equals c+sum(a_i)-2 sum(a_i x_i). Its parity e is fixed. Requiring absolute value at most e gives an integral inclusive interval for sum(a_i x_i). Each negative weight can be converted to a positive weight on the complemented literal, adding its magnitude to both bounds. A reduced ordered decision diagram keeps the next term and the remaining lower/upper target as its state. Four clauses implement each selector and a unit clause enforces the root. Each of the nine sign columns is shared by all affected degree constraints. The linear representation applies only while N<2(B+1). Any positive raw sign model can be verified independently by multiplying the nine signed series with arbitrary-precision integer arithmetic.
