"""Stock-check one deterministic cyclic-to-integer reduction on its exact parent."""
import sys

import stock_macos as stock

candidate = "reductions/Erdos711.erdos_711.parts.i.R3.H2.R1.H2.R1.lean"
stock.child = candidate
stock.expected.pop("proofs/" + stock.problem + ".H2.R1.H1.lean")
stock.expected[candidate] = "2912f0e486aa23aedba1e6303fd4d936f830285b45f4bbabe5ce4fed8d630578"
namespace = stock.target_root + "_H2_R1"
stock.submissions["child"] = (candidate, "reduction", namespace + "_H2_R1.main",
                              namespace + ".H2", stock.parent)

if sys.argv[1:] == ["prepare"]:
    stock.prepare()
elif sys.argv[1:] in (["parent"], ["child"]):
    stock.check(sys.argv[1])
else:
    raise SystemExit("expected a single stage: prepare, parent or child")
