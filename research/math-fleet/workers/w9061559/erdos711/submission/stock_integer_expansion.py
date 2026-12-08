"""Stock-check the two-hypothesis cyclic-to-integer reduction and its finite lift."""
import json
import sys

import stock_macos as stock

candidate = "reductions/Erdos711.erdos_711.parts.i.R3.H2.R1.H2.R1.lean"
lift = "proofs/Erdos711.erdos_711.parts.i.R3.H2.R1.H2.R1.H2.lean"
stock.child = candidate
stock.expected.pop("proofs/" + stock.problem + ".H2.R1.H1.lean")
stock.expected[candidate] = "9fd434de55b7cf6e0ae2e0aee08885d40ec7e79b644d52a9dad94c3bf4ebfaf6"
stock.expected[lift] = "eba0c56513b6b754d3f088fe7af3b5b51296fb882a292275e24ead53759a6d61"
namespace = stock.target_root + "_H2_R1"
stock.submissions["child"] = (candidate, "reduction", namespace + "_H2_R1.main",
                              namespace + ".H2", stock.parent)
stock.submissions["lift"] = (lift, "step", "OMA.solution", namespace + "_H2_R1.H2", candidate)

if sys.argv[1:] == ["prepare"]:
    stock.prepare()
elif sys.argv[1:] in (["parent"], ["child"]):
    stock.check(sys.argv[1])
elif sys.argv[1:] == ["lift"]:
    verdict = json.loads((stock.evidence / "child-verdict.json").read_text())
    if verdict.get("verdict") != "accepted":
        raise ValueError("No accepted reduction verdict")
    if stock.git(stock.checker, "diff", "--cached", "--name-only"):
        stock.git(stock.checker, "-c", "user.name=OMA local preflight",
                  "-c", "user.email=preflight@localhost", "commit", "-m",
                  "Exact locally accepted cyclic-to-integer reduction")
    stock.stage(lift)
    stock.check("lift")
else:
    raise SystemExit("expected prepare, parent, child or lift")
