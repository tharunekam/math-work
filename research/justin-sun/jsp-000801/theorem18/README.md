Download the complete [source and certificate archive](Erdos963-Odd18.tar.gz). Its SHA-256 is `62bd9321cc3e0271b9f671830160376d32492e761335519a6954453f94307b4f`. The manifest and replay instructions apply inside that extracted archive. The principal mathematical documents are also readable below.

# Eighteen positive odd integers contain a dissociated six-set

The written theorem, mathematical dependencies and corollaries for 32 positive reals and 64 arbitrary reals are in [theory/ODD_EIGHTEEN.md](theory/ODD_EIGHTEEN.md). This is a finite threshold within Erdős Problem 963; the all-cardinality assertion remains open.

This packet contains the original rank-zero through rank-four code, the fixed-menu certificates, separate exact verification programs, and the matching verification receipts for 18 positive odd points. The rank-zero and nonzero-rank classification trees are independently checked using integer and rational arithmetic. Programs that reproduce a search may shuffle the order in which they try test sextuples, with fixed seeds. Every successful branch still covers all possible relations. All reference input digests are in MANIFEST.json and SHA256SUMS.

## Reproduce

Use Python 3.12 or later and a C++20 compiler. The independent computations use the Python standard library. The producer replay also requires NumPy. Run these commands from the extracted directory:

    sha256sum -c SHA256SUMS
    python replay.py --out /tmp/odd18-complete-replay

For just the independent verifier chain use a fresh directory:

    python replay.py --independent-only --out /tmp/odd18-independent-replay

Both runs write their outputs to the supplied directory. The elapsed times in some JSON logs depend on the machine; the driver compares geometric inventories, proof states and deterministic certificate bytes. It regenerates all canonical flat inventories independently and checks the 312 nonzero-rank and fifteen rank-zero fixed-menu systems. The independent rank-four algorithm checks the full signed span for all 8,474 normalized bases of the prescribed relation rank.

The 18-point research theorem has no end-to-end Lean proof in this packet. The proof of its positive-real corollary uses the previously recorded four-dimensional positive bound of 14, identified in the mathematical report. Carry the exact statement and its evidence into any subsequent review.

Historical replay receipts refer to the [original archive](https://github.com/tharunekam/math-work/blob/8ff3408b7aa08c53c1c943f93579821f8f2711f4/research/justin-sun/jsp-000801/theorem18/Erdos963-Odd18.tar.gz).
