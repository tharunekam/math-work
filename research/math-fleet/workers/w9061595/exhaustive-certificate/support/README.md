# W595 shared state and palette tables

The generator reads the original eleven-point enumerator's binary files and produces typed Lean tables for orbit coverage and palette reflection. Every representative has one fused natural number containing its ordered triangle IDs, its associated colors, and the global labeling index. The low d base-165 digits are the triangle IDs. The next d base-11 digits are the colors. The remaining quotient is the order index. Zero-valued high digits survive because the record depth fixes both list lengths.

The original files use eighteen bytes per representative with the first d triangle IDs in order. Each color record has a little-endian four-byte label index followed by exactly d colors. The label table contains eleven bytes per order. The generator rejects malformed lengths, out-of-range field values, nonpermutations and repeated triangle IDs within a representative. It decodes every fused integer and compares all fields with the original record. The JSON receipt includes input and generated-file SHA-256 values.

Run with Python 3. The data directory must contain `orders.bin`, `layer-d.bin` and `color-d.bin` for the requested depths.

```sh
python3 generate.py /path/to/enumeration/data generated --chunk-size 128 --proof-chunks
python3 generate.py /path/to/enumeration/data sample --layers 0 1 3 17 --chunk-size 2 --proof-chunks
```

Use an empty output directory for each invocation. `E19Tables.lean` is emitted only for a complete 18-layer run. Depth selection preserves every original row index. Choose a smaller chunk size to benchmark kernel cost. Generation produces proposed Lean files; the proof checker supplies verification for each emitted Boolean batch.

In the pinned verifier, put `EnumCodes.olean`, `EnumPalette.olean` and their upstream dependencies on `LEAN_PATH`. In the generated directory, add that directory to `LEAN_PATH`. Run `lean -j1 -DautoImplicit=false -o Module.olean Module.lean` in this order:

1. `E19TablesBase`.
2. `E19OrderTable` and the requested `E19LayerNN` modules.
3. `E19PaletteWord`. The general theorem `wordOK_sound` converts each fused-word check into the registered semantic palette result.
4. The requested `E19PaletteNN_CCC` chunks, followed by `E19PaletteLayerNN`.
5. `E19Tables` after all eighteen layers compile.

The public names are `E19Data.states d`, `E19Data.witnesses d`, `E19Data.orders` and `E19Data.orderAt i`. Each layer exposes `statesNN`, `witnessesNN`, `wordsNN` and the fixed-size `wordsNN_CCC` chunks. Label values and triangle indices are zero-based. The global wrapper gives empty arrays outside the eighteen depths.

The independent enumerator replay covered 56,461 representatives, 1,858,128 incidences, 225,325 self partners and 1,632,803 occupied distinct partners. The pre-existing pinned checker accepted semantic `PaletteReflect`, `EnumPalette` and five direct witnesses, including an actual 17-triangle representative. Wall-clock cost of a full generated palette layer and complete-table verification are separate open measurements.
