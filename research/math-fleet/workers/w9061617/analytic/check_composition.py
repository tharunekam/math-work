"""Run the conditional checker and then replay its four concrete inputs in isolated Lean namespaces."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy

here = Path(__file__).resolve().parent
context = runpy.run_path(str(here.parent / "verification/check_mass_bridge.py"))
formal, result, lake, run = (context[k] for k in ("formal", "result", "lake", "run"))
report = context["report"]
report["phase"] = "four-source unconditional composition"
report.pop("exit_code", None)
staging = runpy.run_path(str(here / "compose_clean_fork.py"))
output = formal / "W843Replay"
try:
    staging["stage"](context["upstream"], context["source"], output)
    report["relocated_sources"] = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(output.glob("*.lean"))}
    report["input_blobs"] = list(staging["BLOBS"])
    with (formal / "lakefile.toml").open("a", encoding="utf-8") as config:
        config.write('\n[[lean_lib]]\nname = "W843Replay"\nglobs = ["W843Replay.+"]\n')
        config.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    run([lake, "build", "W843Replay.Component3"], formal, "original-component-3")
    trivial_source = (here / "DirectTrivialPair.lean").read_text(encoding="utf-8")
    first, body = trivial_source.split("\n", 1)
    assert first == "import Expdb.ExponentialSums.ExponentPairs"
    trial = output / "DirectTrivialPair.lean"
    trial.write_bytes(("import W843Replay.Component3\nnamespace W843Replay.Source3\n" +
                       body + "\nend W843Replay.Source3\n").encode())
    out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", trial],
              formal, "direct-trivial-pair")
    print(out, flush=True)
    match = re.search(r"Expdb.direct_zero_one_pair' depends on axioms:\s*\[([^\]]*)\]", out)
    assert match, out
    report["direct_trivial_pair_axioms"] = sorted(x.strip() for x in match[1].split(","))
    assert set(report["direct_trivial_pair_axioms"]) <= context["kernel"]["ALLOWED"]
    report["direct_trivial_pair_sha256"] = hashlib.sha256(trivial_source.encode()).hexdigest()
    for i in (1, 2, 4):
        run([lake, "build", f"W843Replay.Component{i}"], formal, f"original-component-{i}")
    run([lake, "build", "W843Replay.MassBridge"], formal, "bridge-module")
    out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", output / "RegisteredMass.lean"],
              formal, "unconditional-registered-mass")
    print(out, flush=True)
    match = re.search(r"W843Replay.registered_mass' depends on axioms:\s*\[([^\]]*)\]", out)
    assert match, out
    report["unconditional_axioms"] = sorted(x.strip() for x in match[1].split(","))
    assert set(report["unconditional_axioms"]) <= context["kernel"]["ALLOWED"]
    report["unconditional_type"] = staging["MASS"]
    report["unconditional_exit"] = 0
finally:
    (result / "composed-receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("COMPOSED_MASS_RECEIPT", json.dumps(report, ensure_ascii=True), flush=True)
