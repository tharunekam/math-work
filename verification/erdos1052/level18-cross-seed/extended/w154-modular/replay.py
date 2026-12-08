"""Replay the 263-row W154 adapter in the genuine, staged canonical Lake project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

CANONICAL_MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
W154 = {
    "Repeated53Levels": "48051836f75e85b0688e983db26d51cee3e24d705ee440a70062e482b93d48b5",
    "UnitaryOrdinaryPaths": "240e13a05ca3823f1951a4aba758e0fa7d8601b39d53655bc3123c904fb47b30",
    "Unitary53OddPaths": "074e27bbb48e0c41e716af6574b634b4c22d840b7d356b06bfd596049b28dbae",
}
NAMES = [
    "Level18W154Bindings.equations", "Level18W154Bindings.laws", "Level18MathlibBridge.ordinary",
    "Level18AllUnitaryExclusions.exclusions", "Level18AllUnitaryExclusions.forbidden",
    "Level18AllUnitaryExclusions.original_exclusions",
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def register_libraries(formal):
    """Register staged OMA libraries in this disposable Formal Conjectures checkout."""
    import tomllib
    config = formal / "lakefile.toml"
    data = tomllib.loads(config.read_text())
    existing = {item["name"] for item in data.get("lean_lib", [])}
    with config.open("a") as file:
        for name in ["OMAStatements", "OMAReductions"]:
            (formal / name).mkdir(exist_ok=True)
            if name not in existing:
                file.write(f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\n'
                           'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["evidence", "formal", "canonical", "prime-replay", "stage", "receipt"]:
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--transfer", type=Path)
    opts = parser.parse_args()
    evidence, formal, canonical = (p.resolve() for p in [opts.evidence, opts.formal, opts.canonical])
    stage, receipt = opts.stage.resolve(), opts.receipt.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    receipt.parent.mkdir(parents=True, exist_ok=True)
    packet = Path(__file__).resolve().parent
    rec = {"commands": [], "sources_sha256": {}}
    def run(args, directory, env=None):
        cp = subprocess.run(args, cwd=directory, env=env, capture_output=True, text=True)
        rec["commands"].append({"argv":args, "cwd":str(directory),"exit":cp.returncode,
                                "stdout":cp.stdout,"stderr":cp.stderr})
        receipt.write_text(json.dumps(rec,indent=2)+"\n")
        if cp.returncode:
            sys.stderr.write(cp.stdout + cp.stderr)
            cp.check_returncode()
        return cp.stdout.strip()
    for key, here in [("formal", formal), ("mathlib", formal/".lake/packages/mathlib"),
                      ("canonical", canonical), ("evidence", evidence)]:
        rec[key+"_commit"] = run(["git", "rev-parse", "HEAD"], here)
    if rec["formal_commit"] != FORMAL or rec["mathlib_commit"] != MATHLIB:
        raise ValueError("The Formal Conjectures or Mathlib revision differs from the registered toolchain")
    if LEAN not in run(["lean", "--version"], formal):
        raise ValueError("The Lean release differs from the registered toolchain")
    register_libraries(formal)
    run(["lean", "--run", str(canonical/"tools/oma_stage.lean"), str(canonical),
         CANONICAL_MODULE, "--git"], formal)
    run(["lake", "build", CANONICAL_MODULE], formal)
    paths = run(["lake", "env", "printenv", "LEAN_PATH"], formal).split(os.pathsep)
    lean_path = os.pathsep.join([str(stage)] + [str((formal / path).resolve()) for path in paths if path])
    env = dict(os.environ, LEAN_PATH=lean_path, LEAN_NUM_THREADS="1")
    run([sys.executable, str(opts.prime_replay.resolve()), str(evidence), str(stage)], evidence, env)
    names = []
    for name, expected in W154.items():
        src = evidence / "research/math-fleet/workers/w154/valuation53" / (name + ".lean")
        if digest(src) != expected:
            raise ValueError(f"W154 source differs from its real hosted receipt: {name}")
        shutil.copyfile(src, stage / src.name)
        names.append(name)
    transfer = opts.transfer.resolve() if opts.transfer else evidence/"lemmas/Level18W154Transfer.lean"
    for src in [transfer, packet/"MathlibOrdinaryBridge.lean", packet/"Level18W154Bindings.lean",
                packet/"Level18AllUnitaryExclusions.lean"]:
        shutil.copyfile(src, stage/src.name)
        names.append(src.stem)
    for name in names:
        rec["sources_sha256"][name] = digest(stage/(name+".lean"))
        flags = [] if name in W154 else ["-DwarningAsError=true"]
        run(["lean","-j1","-DElab.async=false",*flags,"-o",name+".olean",name+".lean"],stage,env)
        run(["leanchecker","--verbose",name],stage,env)
    audit = "import Level18AllUnitaryExclusions\n\n/-! Audit the complete 263-class W154 application. -/\n\n"
    audit += "\n".join("#print axioms "+name for name in NAMES)+"\n"
    (stage/"Level18AllAudit.lean").write_text(audit)
    result = run(["lean","-j1","-DwarningAsError=true","Level18AllAudit.lean"],stage,env)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lines = result.splitlines()
    if len(lines) != len(NAMES):
        raise ValueError("Unexpected axiom report: "+result)
    for name,line in zip(NAMES,lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        lead = f"'{name}' depends on axioms: ["
        if not line.startswith(lead) or not line.endswith("]") or set(line[len(lead):-1].split(", ")) - allowed:
            raise ValueError("Unexpected axiom report: "+line)
    print(result)

if __name__ == "__main__":
    main()
