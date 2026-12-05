# Compact Dirichlet prefix recurrence for the F7 midpoint source

The F7 input is the registered catalog candidate at commit efe3213b1b50f43839b43ab7dc9281e75f6dda82. Its SHA-256 is d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8. The transformation rewrites the signed Dirichlet recurrence in terms of a single prefix operation and a single extension operation, and derives the five concrete list lookups by definitional equality. It retains the demanding signed arithmetic certificates and removes the custom elaboration allocations from simple data constructors.

The exact transformed source measures 1,298,446 bytes, down 10,025 bytes from 1,308,471. The original source remains in its three existing catalog checks. The transformed module requires fresh kernel verification. Both full sources exceed the standard 524,288-byte intake limit.

Run the generator on the exact F7 source. Supplying the earlier standalone Jones polynomial extraction as a third input produces a core-Lean module that checks precisely the transformed Dirichlet declarations.

```sh
node compact_dirichlet.cjs F7.lean revised.lean FullSignedDirichlet.lean CompactDirichletCheck.lean
lean -j1 -o CompactDirichletCheck.olean CompactDirichletCheck.lean
```

Jones's proof and source are MIT-licensed. This work changes the implementation of the checks in the W100 catalog port.
