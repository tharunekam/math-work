"""Stage full originals from offline, pinned math-work and open-math-agents checkouts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

OUTSIDE_PIN = "6c2d29837a7d69bea907b71a0219e35b207c6072"
LEVEL18_PIN = "5ac73b6a294a623955f97388b24001959d7b0e46"
UPSTREAM_PIN = "688c48fe95ba7b37479061ef2a411c9549fb66c4"
OUTSIDE_UPSTREAM_PIN = "c511a5052153ce46b8291ef9d7a1373eed75e86f"
ROOT_ID = "Erdos1052.erdos_1052.R1"
OUTSIDE = ("BinaryComponent53 LowestCoefficient Common53Successor OutsideSuccessorProduct "
           "OutsideCyclotomicDigit OutsideSectorProduct OutsideSectorSelection OutsidePrimeBalance "
           "OutsidePrimeBinary OutsidePrimeSelection OutsidePrimeCount OutsidePrimePrimary "
           "UnitaryOutsidePrime53 UnitaryOutsidePrime53Refined").split()
HISTORICAL = {
    "Repeated53Levels": "95456554e3cf51df74272fadec2e7688e4425dea",
    "UnitaryOrdinaryPaths": "855c2f0c7be3cdf31ec796dff1ef3de647ed7880",
    "Unitary53OddPaths": "4a71bdadf27bfcc00e11ef37cb21642f421c043b",
    "Level18Multiplier": "e50b4c9d7ecdc7e6132a9123e713fac702f3434e",
}
ROOT_BLOB = "10c01c7ff558c9e08596993653aaa0a764ad4189"
DEEP_BLOB = "d4d484f850bae90c8f1949b38ccec57ce7ac4281"
DEEP_ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1"
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def imports(data):
    # All staged files have ordinary one-module import header lines. Strip nested
    # comments so archived documentation never contributes a dependency.
    text = data.decode()
    nested = re.compile(r"/-(?:(?!/-|-/).)*-/", re.S)
    while nested.search(text):
        text = nested.sub(" ", text)
    lines = [line.partition("--")[0].strip() for line in text.splitlines()]
    out = []
    for line in lines:
        m = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+(.+)", line)
        if m:
            out.extend(m.group(1).split())
    return out


def load_source(repo, pin, path, fallback=None):
    expected = git(repo, "rev-parse", pin + ":" + path).decode().strip()
    if fallback and fallback.is_file():
        data = fallback.read_bytes()
    else:
        data = git(repo, "cat-file", "blob", expected)
    if blob(data) != expected:
        raise ValueError("Pinned blob mismatch: " + path)
    return data, expected


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--math-work", type=Path, required=True)
    ap.add_argument("--upstream", type=Path, required=True)
    ap.add_argument("--outside-files", type=Path)
    ap.add_argument("--level18-files", type=Path)
    ap.add_argument("--output", type=Path, required=True)
    a = ap.parse_args()
    out = a.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    sources = out / "sources"
    sources.mkdir(exist_ok=True)
    recorded = {}
    def add(name, repo, project, pin, path, fallback=None, known=None):
        data, oid = load_source(repo, pin, path, fallback)
        if known and oid != known:
            raise ValueError(f"Unexpected known blob: {name} {oid}")
        local = Path(*name.split(".")).with_suffix(".lean")
        dest = sources / local
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        recorded[name] = {"path": local.as_posix(), "repository": project, "revision": pin,
                          "source_path": path, "git_blob": oid, "bytes": len(data),
                          "sha256": hashlib.sha256(data).hexdigest(), "imports": imports(data)}
    for name in OUTSIDE:
        path = "lemmas/" + name + ".lean"
        add(name, a.math_work, "tharunekam/math-work", OUTSIDE_PIN, path,
            a.outside_files / (name+".lean") if a.outside_files else None)
    for name, oid in HISTORICAL.items():
        folder = "lemmas/" if name == "Level18Multiplier" else "research/math-fleet/workers/w154/valuation53/"
        add(name, a.math_work, "tharunekam/math-work", LEVEL18_PIN, folder+name+".lean",
            a.level18_files / (name+".lean") if a.level18_files else None, oid)
    def upstream(module):
        if module in recorded:
            return
        prefix = "OMAReductions.R_Erdos1052_erdos_1052_"
        if not module.startswith(prefix):
            raise ValueError("Unrecognized canonical module " + module)
        identifier = "Erdos1052.erdos_1052." + module[len(prefix):].replace("_", ".")
        known = {ROOT_ID: ROOT_BLOB, DEEP_ID: DEEP_BLOB}.get(identifier)
        add(module, a.upstream, "lefttosolve2/open-math-agents", UPSTREAM_PIN,
            "reductions/"+identifier+".lean", known=known)
        for dep in recorded[module]["imports"]:
            if dep.startswith("OMAReductions."):
                upstream(dep)
    used = set(dep for row in recorded.values() for dep in row["imports"] if dep.startswith("OMAReductions."))
    for dep in used:
        upstream(dep)
    root_oid = git(a.upstream, "rev-parse", OUTSIDE_UPSTREAM_PIN+":reductions/"+ROOT_ID+".lean").decode().strip()
    if root_oid != ROOT_BLOB:
        raise ValueError("Outside-prime replay and level-18 replay require different root imports")
    manifest = {"formal_conjectures": FC_PIN, "lean": LEAN_PIN, "mathlib": MATHLIB_PIN,
                "fc_source_blob": "8bf54d338ce698892379cac20cec50c8daa6f5c0",
                "outside_pin": OUTSIDE_PIN, "level18_pin": LEVEL18_PIN,
                "outside_canonical_revision": OUTSIDE_UPSTREAM_PIN, "shared_canonical_R1_blob": root_oid,
                "outside_modules": OUTSIDE, "level18_modules": list(HISTORICAL), "sources": recorded}
    (out/"manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")
    print(f"Staged {len(OUTSIDE)} outside-prime, {len(HISTORICAL)} level-18 and "
          f"{len(recorded)-len(OUTSIDE)-len(HISTORICAL)} complete upstream reduction modules")


if __name__ == "__main__":
    main()
