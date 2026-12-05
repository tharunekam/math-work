# Erdős 1052, the exceptional prime 167772161

The target is `OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H3`. The canonical reduction at `97f1e5f518f7fa5cb0049d5c3183667a595b99ed` has SHA-256 `0d7f85b891e39d786f86ce59673267d8032617e8868c29821bfabe7ae45e792f`. Central ownership was confirmed at `5aeb8c72d2cbff41b38ebee46154836849e5f564`.

## What is already known

Mason Hargrave's [Zenodo record 24713536](https://zenodo.org/records/24713536) gives a conditional search in two independent implementations. The release is CC BY 4.0. The archived `erdos1052-v5.zip` has SHA-256 `9c499698bd893217f26c987f4d1f4a5a51ec117d7f09f68dfbd7b1c12946bebd` and matches the record's MD5 `a9d7d5792744d8087bb05de2a1001d95`. The archive's `proofs/verify-thmC/zsearch.py 167772161 --aap 8388608,16777216,8388608 --eap 0,1,2` traversed 694 nodes with maximum depth 24 and largest cutoff of 40 bits. It reported zero unresolved cases and zero solutions. The paper supplies the mathematical search and the task on Left to Solve asks for a kernel-checked proof. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/173872).

## Proof obligations

1. Let a and e be the exponents of 2 and z in n. Isolate the other odd primes S. Show each occurs once, e ≥ 2, a ≥ 8388608, and derive the integer product equation (2^a + 1)(z^e + 1) ∏(p+1) = 2^(a+1) z^e ∏p over S.
2. For each prefix P of S in ascending order, show that the next prime p has p+1 = 2^b z^j D where D is a product of distinct available roots. Show that skipping p requires either a proper divisor of p or a proved cutoff for the remaining tail.
3. Bound the product over remaining primes. For each internal prime select one child. Uniqueness of parents makes these selected children distinct. Product cancellation then bounds the tail by the product of bottom-prime weights. Separately bound the two kinds of bottoms, with and without prefix children.
4. Interpret the finite arithmetic tree in Lean and prove its traversal covers every admissible prefix. Alternatively, establish the sharper fixed-stem bound for the peeled squarefree part using Hargrave's checked gap theorem and explicit divisor witnesses.
5. Apply the bridge to the exact H3 type, check the axioms of the assembled proof, run the official pinned checker, repeat on a clean submission branch and recheck competing filings before publishing.

The archived search receipt alone does not discharge the Lean coverage theorem. This is a research checkpoint, with exact H3 verification pending.
