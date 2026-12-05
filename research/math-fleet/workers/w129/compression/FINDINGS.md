# Explicit-hint compression for Erdős 107 H4

The seed-23 input is the verified positive LRAT in `cert/H4.lrat.gz`. The core has 9,558 input clauses, 11,493 learned clauses and 333,692 explicit antecedents. Run the two scripts from the worker directory with Python 3, passing `cert/H4.lrat.gz` as the single argument. Both scripts use the same checked parser as the proof assembler.

With unsigned variable-length integers, LZMA reduced the antecedent rows to 420,632 bytes. Sorting the indices within each row, relabeling them by descending global use, then selecting the best symmetric difference against the preceding 128 rows reduced the LZMA data to 348,840 bytes. Treating antecedents as unordered requires a propagation algorithm that can recover a valid checking order.

The 348,840 bytes exclude the frequency permutation, literal rows, Lean checker, decoding code and source-text encoding. The best measured LZMA sizes for the input and learned clauses contributed another 120,280 bytes, even before these remaining costs. At 5 text bytes per 4 encoded bytes, those three components alone would occupy 586,400 bytes. This tested representation exceeds the 524,288-byte submission limit. The eight explicit-hint leaf sources each fit the limit.
