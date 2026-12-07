# Monochromatic full copies in lexicographic products

If every coloring of each of two ordered factors with a fixed palette contains a monochromatic copy of that factor, the same holds in their lexicographic product. The inner copy may vary from one row to the next. Choose its color in each row, thin the outer factor by those colors, and combine the embeddings.

`FiberwiseLex.lean` assembles the embedding and proves injectivity together with preservation and reflection of both coordinates’ lexicographic relation. This theorem uses no axioms. `ConstantOrderCopy.lean` proves the monochromatic copy theorem for arbitrary relations and palettes using `Classical.choice`.

Both modules use only Lean core. From this directory, run the following with the toolchain specified in `lean-toolchain`.

```sh
LEAN_PATH=. lean -j1 -DElab.async=false -DwarningAsError=true -o FiberwiseLex.olean FiberwiseLex.lean
LEAN_PATH=. lean -j1 -DElab.async=false -DwarningAsError=true -o ConstantOrderCopy.olean ConstantOrderCopy.lean
```

The verification receipt records the exact source hashes, kernel version, commands, stdout and object hashes from a clean replay. These two lemmas are research results for the ordinal graph problem. The complete ordinal classification remains open.
