# Stock Lean proof of the explicit ambient incidence structure

The official Lean 4.33.1 executable accepted all 60 source modules. The final module proves that every ambient line is well formed and that no point-pair occurs twice. It certifies the concrete numbers of lines and pairs, the inclusion of every signed external line, the number and closedness of the external Steiner systems and their disjointness. The seven theorem declarations and their exact axiom reports are in `receipt.json`. Only `propext` and `Quot.sound` occur, as listed separately for each declaration.

The original Lean source has SHA-256 `9a52e7b6a9c75f0f75043314efc3637c6719669c9ca8fa2dfe80189a2ee355d6`. The generator checked both full copies of the canonical row sequence in that source for exact equality. The staged Lean modules store each concrete triple as a 24-bit word, check each chunk against the actual incoming and outgoing masks for unordered pairs, and compose using the generic append theorem.

Run `bash verify.sh` with the official Lean v4.33.1 executable on PATH or via the `LEAN` environment variable. Its distribution SHA-256 was 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235. The method's presentation on the sibling 131-block model gives additional context.
