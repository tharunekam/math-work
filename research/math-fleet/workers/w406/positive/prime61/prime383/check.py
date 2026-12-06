"""Check the sharp prime-383 horizon and the two closed descendant proofs.

The predecessor reduction is not stock-accepted. Extract its exact first child
definition and establish definitional equality to W114's original HasWitness.
The three new files run byte-for-byte under that declaration; no private check
is recorded as upstream stock acceptance.
"""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(sys.argv[1]).resolve()
FORMAL = ROOT / "formal"
RESULTS = ROOT / "results"
SOURCE = ROOT / "work/research/math-fleet/workers/w406/positive/prime61"
DONOR = ROOT / "stream-source/research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development"
R = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1"
PARENT = R.removesuffix(".H1.R1")
R_MODULE = "R_" + R.replace(".", "_")
P_MODULE = "R_" + PARENT.replace(".", "_")
REPORT = {"source_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "scope": "Private Lean verification at the predecessor's exact H1 declaration",
          "predecessor_stock_status": "UNVERIFIED", "commands": [], "axioms": {}, "sha256": {}}
OUT = RESULTS / "prime383-native.json"


def save():
    OUT.write_text(json.dumps(REPORT, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def run(args):
    child = subprocess.run(args, cwd=FORMAL, capture_output=True, encoding="utf-8", errors="replace",
                           timeout=1500)
    REPORT["commands"].append({"argv": args, "exit": child.returncode,
                               "stdout": child.stdout, "stderr": child.stderr})
    save()
    print(" ".join(args), child.stdout[-2800:], child.stderr[-1200:], flush=True)
    return child


def source(module, data, digest=None, auto=False):
    actual = sha256(data).hexdigest()
    if digest is not None and digest != actual:
        raise ValueError("Source digest mismatch at " + module)
    REPORT["sha256"][module] = actual
    src = FORMAL / (module + ".lean")
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(data)
    obj = ".lake/build/lib/lean/" + module + ".olean"
    (FORMAL / obj).parent.mkdir(parents=True, exist_ok=True)
    result = run(["lake", "env", "lean", "-DautoImplicit=" + ("true" if auto else "false"),
                  "-DwarningAsError=true", "-o", obj, module + ".lean"])
    return result.returncode == 0


def audit(module, names):
    path = FORMAL / "PrivatePrime383Audit.lean"
    path.write_text("import " + module.replace("/", ".") + "\n" +
                    "".join("#print axioms " + name + "\n" for name in names), encoding="utf-8")
    result = run(["lake", "env", "lean", "-DwarningAsError=true", path.name])
    result.check_returncode()
    for name in names:
        match = re.search(re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", result.stdout)
        if match:
            entries = [a.strip() for a in match.group(1).split(",") if a.strip()]
        elif name + "' does not depend on any axioms" in result.stdout:
            entries = []
        else:
            raise ValueError("Missing axiom report " + name)
        if set(entries) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom in " + name)
        REPORT["axioms"][module + "/" + name] = entries
        save()


save()
for stem in ("LocalRule", "OneStep"):
    if not source("MathFleet/W114/" + stem, (DONOR / (stem + ".lean")).read_bytes()):
        raise RuntimeError(stem)
if not source("MathFleet/W406/HorizonFreePrice", (SOURCE / "HorizonFreePrice.lean").read_bytes()):
    raise RuntimeError("HorizonFreePrice")
lower = source("MathFleet/W406/Horizon383Lower", (SOURCE / "prime383/Horizon383Lower.lean").read_bytes())
if lower:
    audit("MathFleet/W406/Horizon383Lower", ["MathFleet.W406.Prime383Horizon.lower_bound"])
horizon = lower and source("MathFleet/W406/Horizon383", (SOURCE / "prime383/Horizon383.lean").read_bytes())
if horizon:
    audit("MathFleet/W406/Horizon383", ["MathFleet.W406.Prime383Horizon.attainable"])
minima = source("MathFleet/W406/ChildCutoffMinima", (SOURCE / "prime383/ChildCutoffMinima.lean").read_bytes())
if minima:
    audit("MathFleet/W406/ChildCutoffMinima",
          ["MathFleet.W406.Prime383Children.cutoff_" + str(n) for n in (487, 751, 1117, 1531)])
parent = (SOURCE / "next-frontiers/reductions" / (PARENT + ".lean")).read_bytes()
assert sha1(b"blob " + str(len(parent)).encode() + b"\0" + parent).hexdigest() == "512b1e587343b3b3c0e9f514e57f17aa3b7cd7df"
text = parent.decode("utf-8")
start = text.index("def H1 : Prop :=")
end = text.index("/--", start)
definition = text[start:end]
assert definition.count("def ") == 1 and "theorem " not in definition
contract = ("import MathFleet.W114.LocalRule\n\n/-! Exact predecessor declaration and its agreement with the historical witness. -/\nopen Finset\nnamespace OMA." + P_MODULE + "\n" +
            definition + "\ntheorem agrees_with_original : H1 = MathFleet.W114.HasWitness " +
            "41 383 0 70368744177664 {13,43,47,61,127,151,383} := rfl\nend OMA." + P_MODULE + "\n")
if not source("OMAReductions/" + P_MODULE, contract.encode(), auto=True):
    raise RuntimeError("Exact predecessor contract")
audit("OMAReductions/" + P_MODULE, ["OMA." + P_MODULE + ".agrees_with_original"])
r5 = (SOURCE / "prime383/reductions" / (R + ".lean")).read_bytes()
good = source("OMAReductions/" + R_MODULE, r5, "99c154fe461db066777f4ea6e45140e9e50353a897c9a724befeff16f8cf0324", auto=True)
arms = []
if good:
    audit("OMAReductions/" + R_MODULE, ["OMA." + R_MODULE + ".main"])
    for n, digest in [(3, "9c26d9bcb753766984d0db5bc4cbc401ba8ecba2431b65402861dfb5ee334efb"),
                       (4, "10e0a16563aed9a0b9a921a0ab69d3570b42df556715322346ed18bbe3e478f0")]:
        module = "Prime383Child" + str(n)
        ok = source(module, (SOURCE / "prime383/proofs" / (R + ".H" + str(n) + ".lean")).read_bytes(),
                    digest, auto=True)
        if ok:
            audit(module, ["OMA.solution"])
        arms.append(ok)
REPORT["results"] = {"sharp_horizon": horizon, "lower_bound": lower, "child_cutoff_minima": minima, "reduction": good, "H3_H4": arms}
save()
if not horizon or not minima or not good or arms != [True, True]:
    raise SystemExit(1)
