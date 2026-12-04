# Hint-free p00 replay experiment

The 205,219-byte capsule identifies 20,454 original input clauses and supplies 10,621 derived rows, including a final empty clause. It contains no propagation hints. Its SHA-256 is `44837b5b41203c4c020a3a9a475fc8f9fdea42e541f1f3d80d44f9cad64729ff`. Base64 uses 273,628 ASCII bytes and leaves 250,660 bytes of a 524,288-byte source allowance for the decoder, geometric input interpretation and checking machinery.

The original p00 source CNF has 8,517 variables and 200,160 clauses. Starting from its verified 14,501-step trace, the extractor selects referenced input clauses, removes identical rows, and stores the learned clauses in chronological order. A watched-literal reconstructor performs unit propagation on the negation of each proposed clause. It never receives original hints. After root propagation reaches a contradiction, reverse dependencies select sufficient earlier clauses. Thirteen passes reached a fixed point.

Decoding the final bytes, reconstructing fresh explanations, and running an independent Python RUP checker established all 10,620 intermediate rows and the final empty clause relative to the selected p00 DIMACS inputs. The final reconstruction performed 9,495,921 watch visits, 7,275,768 tail-literal examinations and 2,660,666 variable assignments including assumptions. Independent replay checked 1,137,447 antecedent references. These are native operation counts. The evidence does not include a full Lean compilation of the terminal capsule or a proof of every original input's geometric meaning.

## Wire format

All unsigned integers use unsigned LEB128. The first field is the number of input IDs, followed by the ascending 1-based original DIMACS clause IDs encoded as gaps from zero. The next field is the number of learned clauses. Each clause starts with its length, followed by the sorted literal codes as gaps from zero. A literal code is twice its variable number plus one for a positive literal. Reordering a clause preserves its disjunction. Decoding consumes the entire capsule. The certificate applies to the single fixed q2552/p00 branch.

## Kernel controls

`HintFreeControl.lean` imports the corrected `Compact33` module. Its hint proposer searches for unit or conflicting clauses. The existing sound RUP checker verifies the proposed explanation. Four ordinary `decide +kernel` controls use actual p00 rows with respectively 3, 16, 64 and 128 original antecedents. The file stores each local antecedent set in original clause-ID order and supplies no hint sequence. For rows that cite earlier learned clauses, the local implication takes those earlier rows as inputs. The four controls do not assert p00 unsatisfiability. The separate native implementation uses watched literals; this small calibration scans its local antecedents directly.

With a staged `Compact33.olean`, run `lake env lean HintFreeControl.lean`. For the repository's single-file harness, concatenate corrected `Compact33.lean` and the lines of `HintFreeControl.lean` following its first import. The four controls use 6, 136, 2,080 and 8,256 antecedent scans and 14, 394, 4,297 and 18,230 literal tests before replaying their reconstructed hints.

## Reproduction

Compile with `g++ -O3 -std=c++17 reconstruct.cpp -o reconstruct`. Then run `python measure.py <artifact-15877508811.zip> ./reconstruct output` with Python 3.11+ and assertions enabled. The output directory receives the regenerated binary capsule, machine receipt, and diagnostic source rows. The receipt binds the original ZIP, CNF and trimmed proof by SHA-256. Native timing depends on the CPU. The branch-wide kernel implementation would need sound input reconstruction, a kernel-executable proposal generator, and bounded proof chunks. None of the native programs are trusted by Lean.

[Original p00 artifact](https://github.com/tharunekam/math-work/actions/runs/47403456556/artifacts/15877508811) · [Corrected Compact33 checkpoint](https://github.com/tharunekam/math-work/commit/a5f355519aa9f9dc0a9422d22578cc3e37159657)
