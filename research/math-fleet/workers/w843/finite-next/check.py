"""Compile a complete certificate in dependency order with standard-axiom receipts."""

from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys


def main():
    generated, objects, results = map(Path, sys.argv[1:4])
    generated = generated.resolve()
    objects = objects.resolve()
    results = results.resolve()
    objects.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(objects) + os.pathsep + env.get("LEAN_PATH", "")
    receipts = []
    modules = (generated / "modules.txt").read_text(encoding="utf-8").splitlines()
    exact = modules[-1]
    cutoff = exact.removeprefix("Exact")
    expected = {
        "WeightedCover": ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"],
        "Reflection" + cutoff: ["coversFromPrimes_flip", "no_cover_of_even_profile"],
        "OddReflection": ["coversFromPrimes_oddFlip", "blocked_of_oddFlip"],
        "Witness" + cutoff: ["integer_cover", "translated_residues", "period_eq_prime_product", "consecutive_units"],
        "Cases" + cutoff: ["no_cover_from_primes"],
        exact: ["cover_lower", "not_cover_upper", "cover_iff", "exact_on_interval"],
    }
    audit = json.loads(Path(sys.argv[4]).read_text(encoding="utf-8")) if len(sys.argv) == 5 else None
    if audit is not None:
        assert set(audit) <= set(modules)
    for module in modules:
        assert module.isidentifier()
        source = generated / (module + ".lean")
        blob = source.read_bytes()
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", blob):
            raise ValueError("invalid source: " + module)
        obj = objects / (module + ".olean")
        command = ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(generated), "-o", str(obj), str(source)]
        r = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = r.stdout.decode()
        (results / (module + ".log")).write_text(log, encoding="utf-8", newline="\n")
        print(module, r.returncode, log, flush=True)
        record = {"module": module, "command": command, "source_sha256": sha256(blob).hexdigest(),
                  "exit": r.returncode, "axioms": {}}
        receipts.append(record)
        (results / "commands.json").write_text(json.dumps(receipts, indent=2) + "\n", encoding="utf-8", newline="\n")
        if r.returncode or "sorryAx" in log or "uses 'sorry'" in log:
            raise SystemExit(r.returncode or 1)
        if audit is not None and "warning:" in log:
            raise ValueError("compiler warning: " + module)
        for name in (audit if audit is not None else expected).get(module, []):
            namespace = "Weighted" if module in {"WeightedCover", "OddReflection"} else exact
            fullname = name if audit is not None else "Fleet687." + namespace + "." + name
            regex = "'" + re.escape(fullname) + r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])"
            rows = re.findall(regex, log)
            if len(rows) != 1:
                raise ValueError("missing axiom report for " + fullname)
            axioms = {a.strip() for a in rows[0].split(",") if a.strip()}
            if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(str(axioms))
            record["axioms"][fullname] = sorted(axioms)
        record["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
    (results / "commands.json").write_text(json.dumps(receipts, indent=2) + "\n", encoding="utf-8", newline="\n")
    (results / "success.json").write_text(json.dumps({"modules": len(modules), "exit": 0,
            "theorems": sum(len(q["axioms"]) for q in receipts)}, indent=2) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
