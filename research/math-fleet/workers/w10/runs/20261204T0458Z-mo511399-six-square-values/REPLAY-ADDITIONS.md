# Replaying the W10 additions

All paths in this note are relative to the MO511399 run directory. Work in
a disposable checkout so that regenerated receipts do not change the archive.

* `elkies-isogeny`, `isogeny-transport`, `dujella-peral-six`, and
  `published-progressions` use the sibling `independent-route` helpers and
  three compressed Rubinstein tables. Their exact copies are present in this
  run. For the two-quotient historical comparison the specific Cremona
  `intpts.210000-219999-pair4.json` receipt is also present.
* `coefficient-ap/pell_classes.py` uses the archived sibling
  `elliptic-search/{cf_residue,cf_pell,fixed_pell}.py`, with SymPy.
* `paired-parabolas-controls/replay.py` and `complement.py` are standalone
  standard-library checks. They use the catalog snapshot stored with them.
* `four-family-jumps/scan_ranked.py` can replay the 114 frozen candidate
  curves directly using the saved ranking and candidates. In a disposable
  copy of the run, copy the `pell-specializations`, `last-five-curve`, and
  `elliptic-search` **contents** from the frozen `checkpoint-generalized-four`
  packet into same-named sibling directories, preserving their relative
  layout. Build `pell-specializations/stream_cf` using
  `g++ -O3 -std=c++17 pell-specializations/stream_cf.cpp -lgmpxx -lgmp -o pell-specializations/stream_cf`.
  Then run `python four-family-jumps/scan_ranked.py`. This replays the exact
  bounded integer-point calculation, without regenerating the earlier
  candidate-selection history. Its independent receipt remains in
  `next-families-independent/`.

The official Filz project receipt is a separate, already merged submission:
`checkpoint-0830/prior-upstream/filz/`. None of the mathematical search
receipts listed above is an official Lean checker verdict or a solution of
MO511399.
