# Source review of MO154342 and MO293622

Both statements were read in the local canonical snapshot `candidate-source-0507/statements/`. The controller's 05:00 UTC pull-request screen found the two exact roots unoccupied. This memo records source and feasibility only. Neither target was claimed.

## MO154342

The revised question asks for a satisfiable finite system of restricted quasigroup constraints that forces at least one operation in every model to be outside every group isotopy class. The allowable restrictions include a lower bound on the carrier size, a non-isotopy condition between different named operations, and a constraint forbidding a quasigroup completion of a specified transitivity equation. In particular, specifying a five-element carrier would impose an upper bound absent from the question. The comment exchange explicitly addresses the one-element objection to an earlier wording. [Revised question and comments](https://mathoverflow.net/q/154342)

The canonical statement omits the optional lower-bound parameter, retains distinct operation symbols within each constraint, and quantifies over all nonempty carriers. Producing a positive example for this stronger assertion would also answer the source. A finite satisfiability witness would settle only the existential model clause. The remaining implication quantifies over all models of that same system. No full construction or exact prior resolution was identified in this source review.

## MO293622

Identify subsets of the union of the finite ordered blocks with binary words by membership. In a variable-cell cube, positions in cell B_i carry variable i, positions in the base are fixed at one, and all other positions are fixed at zero. The requirement that the least members of the disjoint cells form one specified full block gives exactly the corresponding sectional variable-word condition. Arbitrary strictly ordered blocks of integers have the same order type as consecutive intervals of their cardinalities. The main positive canonical assertion is therefore existence of an infinite sequence in Liu's ENSH²₂. [Original question](https://mathoverflow.net/q/293622) [Lu Liu, Definition 3.3 and Theorem 3.5](https://arxiv.org/abs/2012.13588)

Theorem 3.5 identifies this existence assertion with the existence of a variable-word infinite coloring having no solution computable relative to that coloring. Theorem 4.6 rules out sequences beginning in 2. The 2021 presentation, Theorem 20, states the consequence for a 2 in any position. The finite negative result for four blocks of size 2 was already computed by Adam P. Goucher. A single admissible or inadmissible tuple does not decide infinite sequence existence. No short all-prefix argument or subsequent resolution of the exact unrestricted VWI version was identified in this audit. [Liu's 2021 slides](https://web.math.wisc.edu/logic/OW21/talks/Liu.pdf) [Goucher's SAT result](https://mathoverflow.net/a/293359)

The later result on the **ordered** variable word theorem concerns the stronger ordered formulation. Its constructive degree bound does not state effective truth of unrestricted VWI. [Liu and Patey, 2026](https://arxiv.org/abs/2606.12962)
