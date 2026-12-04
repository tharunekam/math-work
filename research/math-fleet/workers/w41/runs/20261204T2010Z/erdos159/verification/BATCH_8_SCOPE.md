# Batch 8: representative graph elaboration and general trace coupling

Run 47421934913 compiled thirteen of fifteen source modules. The new private
cover and arithmetic estimate compiled with empty stdout and stderr. The
representative graph's ordinary `def` prevented type-class synthesis from
seeing the underlying comap adjacency; the resulting failed elaboration
caused the downstream all-private module's missing-import error. The complete
failed artifact is archived in `attempt-7`.

The repair makes the graph an `abbrev` and applies the pinned edge-membership
theorem directly. It does not change a hypothesis or increase heartbeat
limits. Independent audit modules now run even when an unrelated module fails,
but the runner rejects any compilation error or audit error and only performs
the success-path axiom aggregation after every required command succeeds.

`C4TraceCoupling` supplies a general structural lemma: for an anchor set I and
a vertex v outside I, the traces into I of distinct neighbors of v are
pairwise disjoint in a C4-free graph. Their total size is at most |I|. If every
trace has at least r elements, the number of those neighbors times r is at most
|I|. Independence, maximality, a finite ambient graph, and r>0 are not needed;
the condition v outside I is retained. These statements were hand reviewed,
but the new source still requires a pinned compiler receipt.

The batch requests sixteen source modules and sixty-two named axiom reports.
The exact Erdős 159 theorem is still unproved, with one root `sorry` and no
upstream submission ready.
