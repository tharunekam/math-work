#!/usr/bin/env python3
"""Strictly compile and replay only the joint Signatures module.

The component verifier is read-only. This script never runs the component
compilers or kernel replays and never writes outside this integration directory.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import zipfile

from authenticate import (HERE, ROOT, BRIDGES, ALLOWED, authenticate_components,
                          axiom_reports, check_bytes, identity, require)

RUNTIME = ROOT.parent / "lean-runtime" / "lean-4.33.1-linux"
BIN = RUNTIME / "bin"
MODULES = {
    "lemmas.EndpointGapInvolution3727": "lower/build/lemmas/EndpointGapInvolution3727.olean",
    "lemmas.DecreasingPairWeight7759": "lower/build/lemmas/DecreasingPairWeight7759.olean",
    "lemmas.EndpointWeightCore7759": "lower/build/lemmas/EndpointWeightCore7759.olean",
    "lemmas.EndpointMassLower7759": "lower/build/lemmas/EndpointMassLower7759.olean",
    "lemmas.EndpointMassUpper7759": "upper/build/lemmas/EndpointMassUpper7759.olean",
    "DyadicShellIdentity7759": "dyadic-square/build/DyadicShellIdentity7759.olean",
    "FiniteSquareTelescoping7759": "dyadic-square/build/FiniteSquareTelescoping7759.olean",
    "DyadicSquareBridge7759": "dyadic-square/build/DyadicSquareBridge7759.olean",
}
NAMES = ["consistent_definition", "mark_definition", "lower_contract", "upper_contract",
         "upper_consistent_contract", "before_definition", "interval_contract",
         "interval_difference_contract", "horizon_contract"]


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2) + "\n")


def executable_identity(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    components = authenticate_components(require_builds=True)
    save("preflight.json", components)
    # Lean chooses a package directory before the rest of a dotted module path.
    # Unify byte-identical checked objects so the first `lemmas/` directory does
    # not hide the upper module stored in a different component build root.
    staged = {}
    for name, path in MODULES.items():
        original = BRIDGES / path
        target = HERE / "build" / (name.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        for source in original.parent.glob(original.stem + ".*"):
            suffix = source.name[len(original.stem):]
            if not (suffix.startswith(".olean") or suffix in (".ir", ".ir.sig")):
                continue
            dest = target.parent / source.name
            shutil.copyfile(source, dest)
            a, b = identity(source), identity(dest)
            require(a["sha256"] == b["sha256"] and a["bytes"] == b["bytes"], "staged object mismatch")
            staged[b["path"]] = {"original": a, "staged": b}
    obj_roots = [HERE, HERE / "build"]
    env = os.environ.copy()
    env["PATH"] = str(BIN) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in obj_roots)
    deps = {name: identity(BRIDGES / path) for name, path in MODULES.items()}
    # Bind the actual first custom module found under the exact search path.
    for name, rec in deps.items():
        rel = name.replace(".", "/") + ".olean"
        resolved = next((p / rel for p in obj_roots if (p / rel).exists()), None)
        require(resolved is not None, "missing module resolution: " + name)
        actual = identity(resolved)
        require(actual["sha256"] == rec["sha256"] and actual["bytes"] == rec["bytes"],
                "unexpected module resolution: " + name)
    executables = {name: executable_identity(BIN / name) for name in ("lean", "leanchecker")}
    lower_receipt = json.loads((BRIDGES / "lower/receipt.json").read_text())
    require(executables["lean"] == lower_receipt["compiler"], "compiler changed since lower receipt")
    require(executables["leanchecker"] == lower_receipt["kernel_checker"], "checker changed since lower receipt")
    source_before = identity(HERE / "Signatures.lean")
    commands = []

    def run(label, argv):
        start = datetime.now(timezone.utc).isoformat()
        t = time.monotonic()
        result = subprocess.run(argv, cwd=HERE, env=env, capture_output=True)
        finish = datetime.now(timezone.utc).isoformat()
        out = HERE / (label + ".stdout.log")
        err = HERE / (label + ".stderr.log")
        out.write_bytes(result.stdout)
        err.write_bytes(result.stderr)
        rec = {"label": label, "argv": argv, "cwd": str(HERE), "started_at": start,
               "finished_at": finish, "elapsed_seconds": time.monotonic() - t,
               "exit_code": result.returncode, "stdout": identity(out), "stderr": identity(err)}
        commands.append(rec)
        save("commands.json", commands)
        print(label + ": exit " + str(result.returncode), flush=True)
        if result.returncode != 0:
            print(result.stdout.decode(errors="replace"), end="", flush=True)
            print(result.stderr.decode(errors="replace"), end="", flush=True)
        require(result.returncode == 0, "native failure: " + label)
        require(result.stderr == b"", "unexpected stderr: " + label)
        return result.stdout.decode()

    version = run("version", [str(BIN / "lean"), "--version"])
    require("Lean (version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
            "wrong stock Lean version")
    output = run("compile", [str(BIN / "lean"), "-j1", "-DElab.async=false",
                            "-DwarningAsError=true", "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-o", "Signatures.olean", "Signatures.lean"])
    axioms = axiom_reports(output)
    expected = {"IntegrationSignatures7759." + n for n in NAMES}
    require(set(axioms) == expected, "joint named axiom coverage")
    require(all(set(x) <= ALLOWED for x in axioms.values()), "joint custom axiom")
    replay = run("kernel", [str(BIN / "leanchecker"), "-v", "Signatures"])
    require(replay == "replaying Signatures\n", "wrong target replay")
    require(identity(HERE / "Signatures.lean") == source_before, "joint source changed during verification")
    require(authenticate_components(require_builds=True) == components, "components changed during verification")
    require({name: identity(BRIDGES / path) for name, path in MODULES.items()} == deps,
            "custom import objects changed during verification")
    for pair in staged.values():
        check_bytes((ROOT / pair["staged"]["path"]).read_bytes(), pair["original"], "staged object after replay")
    require({name: executable_identity(BIN / name) for name in executables} == executables,
            "executables changed during verification")

    obj = HERE / "Signatures.olean"
    with zipfile.ZipFile(HERE / "objects.zip", "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        z.write(obj, "Signatures.olean")
    archive = identity(HERE / "objects.zip")
    save("objects.json", {"archive": "objects.zip", "bytes": archive["bytes"], "sha256": archive["sha256"],
                          "restore_under": ".", "objects": [dict(identity(obj), member="Signatures.olean")]})
    local_names = ["Signatures.lean", "authenticate.py", "verify.py", "preflight.json", "commands.json",
                   "objects.json", "objects.zip"]
    receipt = {
        "session": "sess-20261211-2243-7759", "finished_at": datetime.now(timezone.utc).isoformat(),
        "scope": "Exact joint signatures of previously verified endpoint and dyadic finite bridges; no component native reruns and no upstream stock verdict.",
        "lean_version": version.strip(), "executables": executables,
        "environment": {"LEAN_PATH": env["LEAN_PATH"], "PATH_prefix": str(BIN)},
        "custom_module_resolution": deps, "staged_custom_objects": staged, "components": components,
        "commands": commands, "axiom_reports": axioms,
        "compiled_object": identity(obj),
        "local_artifacts": [identity(HERE / name) for name in local_names],
        "result": "JOINT_SIGNATURES_STRICT_AND_KERNEL_ACCEPTED",
    }
    save("receipt.json", receipt)
    print(json.dumps({"result": receipt["result"], "receipt": identity(HERE / "receipt.json"),
                      "compiled_object": receipt["compiled_object"], "named_axiom_reports": len(axioms)}), flush=True)


if __name__ == "__main__":
    main()
