"""Compile the exact W109 auxiliary sources and independently inspect their theorem axioms."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import shutil
import subprocess
import sys

packet = Path(__file__).resolve().parent
project, out = (Path(arg).resolve() for arg in sys.argv[1:3])
out.mkdir(parents=True, exist_ok=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
spec = {'Discrepancy': ('A087597.Discrepancy', ['transition_bounds', 'zero_preserved', 'positive_one_preserved', 'negative_one_preserved', 'escape_growth', 'adjacent_append', 'discrepancy_append']), 'GapCertificate': ('A087597.GapCertificate', ['weights_positive', 'transition_certificate', 'first_exit_certificate', 'chain_certificate', 'sharp_tail_arithmetic']), 'PositiveWitnessesExtended': ('A087597.W109', ['witness_124', 'witness_125', 'witness_126', 'witness_127', 'witness_128', 'witness_129', 'witness_130', 'witness_131', 'witness_132', 'witness_133', 'witness_134', 'witness_135']), 'WordBound': ('A087597.DigitLanguage', ['state_weights_positive', 'all_row_bounds'])}
spec["CensusWitness"] = ("A087597.W109.Census", ["at_least_135"])
results = []
def run(cmd, logname):
    p = subprocess.run(cmd, cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / logname).write_bytes(p.stdout)
    print("command:", *cmd, "\nexit:", p.returncode, "\n" + p.stdout.decode(), flush=True)
    return p.returncode, p.stdout.decode()
def git_sha(path):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
for module, (namespace, names) in spec.items():
    source_dir = packet if module == "CensusWitness" else packet.parent / "formal-next"
    source = source_dir / (module + ".lean")
    dest = project / source.name
    shutil.copyfile(source, dest)
    cmd = ["lake", "env", "lean", "-o", ".lake/build/lib/lean/" + module + ".olean", dest.name]
    code, log = run(cmd, module + ".compile.log")
    declarations = [namespace + "." + name for name in names]
    audit = project / (module + "Audit.lean")
    audit.write_text("import " + module + "\n" + "".join("#print axioms " + d + "\n" for d in declarations))
    auditcmd = ["lake", "env", "lean", audit.name]
    auditcode, text = run(auditcmd, module + ".audit.log") if code == 0 else (None, "")
    axes = {}
    for d in declarations:
        m = re.search(r"^'" + re.escape(d) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text, re.MULTILINE)
        axes[d] = None if m is None else [a.strip() for a in (m[1] or "").split(",") if a.strip()]
    ok = code == 0 and auditcode == 0 and all(v is not None and set(v) <= allowed for v in axes.values())
    results.append(dict(source=source.name, sha256=sha256(source.read_bytes()).hexdigest(), command=cmd,
                        exit=code, audit_command=auditcmd, audit_exit=auditcode, axioms=axes, passed=ok))
report = dict(scope="A087597 auxiliary arithmetic and finite witnesses", run_id=os.environ.get("GITHUB_RUN_ID"),
              research_commit=os.environ.get("GITHUB_SHA"), formal_conjectures=git_sha(project),
              upstream_statement_blob="f52fb8fdafb9e832bf15f6914680f987e572d1da",
              canonical_sha256=sha256((project/"OMAStatements/S_oeis_a087597.lean").read_bytes()).hexdigest(),
              mathlib=git_sha(project/".lake/packages/mathlib"),
              lean=subprocess.check_output(["lake","env","lean","--version"], cwd=project, text=True).strip(),
              passed=all(r["passed"] for r in results), results=results)
(out / "receipt.json").write_text(json.dumps(report,indent=2)+"\n")
sys.exit(0 if report["passed"] else 1)
