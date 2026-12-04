# Exact search reproduction

Install Python 3.12 and `z3-solver==5.4.2.0`. The dependency may be installed
in a local `deps` directory or made available on `PYTHONPATH`. Each run stores
its exact engine source and learned subset clauses. Rational models clear
all denominators before the integer oracle; the current rational runs have
no finite-height restriction. Timeouts mean unknown, not UNSAT.

The final SMT text is stored losslessly with deterministic gzip and base64
encoding to keep the checkpoint small. Decode a run in Python with:

```python
import base64, gzip
from pathlib import Path
p = Path("runs/rational-32-seed964/problem.smt2.gz.b64")
raw = gzip.decompress(base64.b64decode(p.read_bytes()))
p.with_name("problem.smt2").write_bytes(raw)
```

`archive-receipts.json` gives the hashes and sizes of the original bytes.
The first integer run predates the environment-record feature; its frozen
engine and transcript are retained. All three runs used Z3 5.4.2 on Python
3.12.16 in this session. The larger resumed run learned 144 subset clauses
and ended with a 300-second solver timeout. None yielded a counterexample.
