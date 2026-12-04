# Review of the frozen q7841 Lean generation

Reviewed source: `Chain7841.lean`,350,978 bytes, SHA256
`87b636d09be2f941e749bd94768ebf783cfc4b2905e881755301503b91283c31`.
The generated source was reproduced exactly in memory from the reviewed
generator, k256 tree, finite certificates, Bounds file and Conditions file.
No proof source was edited. The machine-readable review receipt is
`audit-generated-source.json`.

No semantic translation defect was found. This is a source review; the full
Mathlib-dependent file still requires the hosted Lean checker.

## Predicate interfaces

The generated G0 has exactly the conjunction returned by
`w35_finite_conditions`. It omits the Python predicate's redundant p>=2
clause, which follows from p.Prime. The outside-I five-budget exception is
retained. Each Gd is G0 together with selected-child obligations at depth d-1,
and each corresponding hGd is obtained from
`w35_lift_finite_conditions hNext hG0 hG(d-1)`.

All explicit C and D facts, the known successor-product divisor, and every
finite arithmetic implication are propositions proved inside Lean. The
generator supplies their statements and candidate data; it does not supply
an assumed Boolean answer.

## Finite parent bounds

For each unknown parent of the numeric child c, the finite statement ranges
over `Fin (t/c+1)`, including k=floor(t/c). From `c | p+1`, the divisibility
witness gives p+1=c*k, hence p=c*k-1. Under the temporary assumption p<t,
Presburger arithmetic with the concrete coefficient c gives k<t/c+1. This
is enough to instantiate the finite certificate. Natural subtraction and
the k=0 case match the audited Python statement.

The global minimum-child assumption implies the restricted test over C,
because hC proves every selected witness prime and different from2 and5.
The finite statement therefore establishes p>=t with no unproved parent
restriction. `step_ge` then gives the required beta edge inequality.

## Branch transitions

Every branch first proves that a P-member below the selected prime b already
belongs to I. Membership of b then splits the two exhaustive cases. In this
particular tree, all27 include children have known set exactly I union {b};
there are no additional newly forced primes requiring separate S1 steps.
Thus the generated membership proof using hc for b and hIP for the old set
is sufficient. Every exclude child retains I. Both child thresholds are b+1,
so any newly encountered prime below that threshold must either be below b
or equal b; the generated arithmetic split is exact.

The55 node theorems appear in descending index order, with every child
declared before its parent. The source has65 unique named theorem
declarations overall, including the generic helpers and final wrapper.

## Beta and master arguments

The explicit beta function equals each audited rational weight on I and
defaults to B(p)=(p+1)/(p-1) outside I. The generated hB proves both bounds.
The h4 proof treats every case correctly: default B makes its strict
inequality hypothesis impossible; blocked roots have no incoming successor;
S3 fixes a known parent; a smaller known child contradicts minimality; an
unknown parent uses the certified lower bound and `step_ge`.

The call of `w35_master5_even` retains hP5, the seed factor of5, I-membership,
the threshold, the exact c5 divisor, the known leaves IL, the outside
Mersenne candidates Ms and the z-leaf lower bound. The final `w35_fin32` call
uses the exact m>=32 hypothesis and a rational inequality, with no floating
point approximation.

## Final wrapper

`w35_q7841_core` proves the seed divisor470461 and its complete forced
starting set. `w35_k_q7841` derives both the seed factor of5 and m>=32 from
the exact divisibility hypothesis, then closes the root node. Its hP5
hypothesis is explicit. The unitary-perfect wrapper retains the middle
conclusion hP5 from canonical setup, rewrites the exact exponent at5 to4,
and obtains `2^(2*7841)+1 | 2^m+1` through canonical tpd and the
two-mod-four congruence lemma.

Two limited core-Lean smoke checks passed under Lean4.33.1: kernel decision
after `classical` on a finite quantifier, and rewriting a universally
quantified equality at repeated occurrences in a conjunction. These checks
resolve specific tactic-behavior questions; they are not a compilation of
the generated mathematics. The pending hosted result remains decisive.
