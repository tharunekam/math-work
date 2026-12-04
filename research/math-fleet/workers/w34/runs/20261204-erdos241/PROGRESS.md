# Erdős 241: structural helper milestone

The full target is still unproved; ProofSkeleton.lean contains one explicit sorry and is excluded from checker requests. No official upstream proof or publication status is claimed.

## Checked baseline

Run 47403271969 accepted the four initial signed-sum uniqueness declarations against Lean 4.33.1 and the pinned FormalConjectures/Mathlib runtime. Complete command and axiom receipts are in checks/run-47403271969. The checked source is immutable at commit 8b741929b8d9e078a68ec92c8e10e0089e213c61.

## New source candidates

The next request compiles the extended signed-sum module, affine invariance and padding, an exact sorted signed-domain count, and the exact two-star difference-intersection identity. These new modules have no placeholders but are not yet compiler-verified at this checkpoint.

## Mathematical scope and provenance

The signed nondegenerate image has candidate cardinality k²(k−1)/2 and is disjoint from A. Its union with A gives the classical signed-sum count from Bravo, Ruiz and Trujillo (2012), Theorem 3: https://revistas.unal.edu.co/index.php/recolma/article/download/31840/31872/116356 . This is an exact formalization target, not a new asymptotic breakthrough. For A⊆[1,N], the elementary support interval yields only k²(k−1)/2+k≤3N−2.

The difference-intersection identity D∩(D+(a−b))=(a−A)∪(A−b), with overlap {0,a−b}, gives cardinality 2k−2. Related B3 difference geometry appears in §3.1 of https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf .

The missing research step remains an upper bound with asymptotic coefficient 1. Local/group moment counts alone retain a factor-two obstruction. Interval-sensitive representation inequalities are being investigated separately.
