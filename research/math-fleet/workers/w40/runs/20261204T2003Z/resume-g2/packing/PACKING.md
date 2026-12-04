# Exact DPLL tree transport

The four canonical case trees contain 688,430 preorder tokens. Zero denotes a conflict leaf. A signed nonzero integer chooses a DIMACS variable and the value explored first. The decoder returns zero for a leaf and twice the absolute value plus the negative-sign bit for a decision.

| Case | Decisions | Maximum depth | Replay fuel |
| --- | ---: | ---: | ---: |
| H1 | 87,499 | 44 | 45 |
| H2 | 76,317 | 42 | 43 |
| H3 | 97,024 | 44 | 45 |
| H4 | 83,373 | 43 | 44 |

The generator uses eight depth-dependent Huffman tables. A rank indexes one of the 16 most recently used signed variables or the static alphabet. Each five printable ASCII characters store one 32-bit word. Decoding checks the source bounds. The compiled Lean roundtrip compared the output for every signed token to the original tree and checked full consumption with zero padding. The decoder, Huffman tables, and all four streams occupy 439,872 bytes of Lean source. A kernel test of the first H1 symbol with the large strings ended with signal 9 at 1,460,156 KiB peak resident memory.

The paged format puts 32 words in each small string and sixteen strings in each named group. Its complete generated source uses 457,225 bytes. Lean's kernel verified its first H1 decision with the proof and axiom audit in `paged-kernel-receipt.json`. The full tree roundtrip is a data-integrity check. The remaining mathematical obligation is to connect the coloring to the generated CNF and use sound propagation to establish every conflict.

Run the following from this directory with the pinned Lean 4.33.1 executable in the path.

```sh
python pack.py
python verify.py --lean "$(command -v lean)"
work=$(mktemp -d)
input=$(realpath ../../sat/dpll-probes)
cp Decoder.lean.in pack.py verify.py "$work"
patch -s -d "$work" -p1 < paged-kernel.patch
python "$work/pack.py" --input "$input"
python "$work/verify.py" --lean "$(command -v lean)" --input "$input"
```

`SignedDPLL.lean` proves successful replay is incompatible with a model whenever both assignment and propagation preserve models. The result holds for any token decoder. The checker passes the positive DIMACS variable number to the assignment function. The low bit selects the order of the two Boolean values. Replay starts at depth zero. [Original checker and the four archived trees](../../sat)
