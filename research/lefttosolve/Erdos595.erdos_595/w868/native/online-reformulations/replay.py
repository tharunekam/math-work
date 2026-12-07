#!/usr/bin/env python3
"""Check the pinned ordinary Erdos 595 modules. Default: preloaded, offline replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def once(s, old, new):
    if s.count(old) != 1:
        raise ValueError("Frozen canonical checker does not match its declared adaptation")
    return s.replace(old, new, 1)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("job", type=Path, help="directory with clean evidence, canonical, formal checkouts")
    p.add_argument("--fetch-mathlib-cache", action="store_true", help="explicitly allow the canonical checker to download its public dependency cache")
    p.add_argument("--manifest", type=Path, help="use this pinned module manifest instead of the default packet")
    args = p.parse_args()
    job = args.job.resolve()
    packet = Path(__file__).resolve().parent
    manifest_path = args.manifest if args.manifest is not None else packet / "manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    m = json.loads(manifest_bytes)
    def git_at(path, key):
        return subprocess.check_output(["git", "-C", str(path), "rev-parse", key], text=True).strip()
    for folder, rev in (("evidence", m["frozen_evidence_commit"]), ("formal", m["formal_conjectures"]), ("canonical", m["canonical_base"])):
        if git_at(job / folder, "HEAD") != rev:
            raise ValueError("Wrong local checkout: " + folder)
    if git_at(job / "canonical", "HEAD:data/catalog.json") != m["canonical_catalog_git_blob"]:
        raise ValueError("Wrong upstream problem catalogue")
    if (job / "receipts").exists() or (job / "formal/.lake/build/lib/lean/W868Draft").exists():
        raise ValueError("Use a fresh receipts directory and no preexisting research .oleans")
    # This check happens before any Lake invocation, including the optional cache fetch.
    lock = json.loads((job / "formal/lake-manifest.json").read_text())
    if not args.fetch_mathlib_cache:
        for pkg in lock["packages"]:
            package = job / "formal" / lock["packagesDir"] / pkg["name"]
            if git_at(package, "HEAD") != pkg["rev"]:
                raise ValueError("Missing or mismatched preloaded package: " + pkg["name"])
            subprocess.run(["git", "-C", str(package), "diff", "--quiet", "HEAD", "--"], check=True)
    subprocess.run(["git", "-C", str(job / "formal"), "diff", "--quiet", "HEAD", "--"], check=True)
    sources = job / "evidence/research/math-fleet/workers/w868/ci"
    env = os.environ.copy()
    env.update(GITHUB_WORKSPACE=str(job), GITHUB_SHA=m["frozen_evidence_commit"], LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    if not args.fetch_mathlib_cache:
        env.update(GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    with tempfile.TemporaryDirectory(prefix="w868-exact-histories-") as temp:
        verifier = Path(temp)
        for name, digest in m["verifier_sources"].items():
            data = (sources / name).read_bytes()
            if sha(data) != digest:
                raise ValueError("Pinned verifier differs: " + name)
            (verifier / name).write_bytes(data)
        verifier_main = verifier / "canonical_modules.py"
        text = verifier_main.read_text()
        # RootedAtlas has exactly three #print commands inside W868.RootedAtlas.
        # Lean reports their expanded names. Preserve the ordinary source exactly,
        # and verify both the literal names and the SHA before qualifying them.
        dispatch = (
            '    parsed = core.source_metadata(data, allowed_quoted_imports=(PROBLEM_MODULE,))\n'
            '    if core.sha256(data) == "cb8880511f7bb4bbfd562133df774ca1b9e348ee1be78e2315f5c6798680f869":\n'
            '        if parsed["expected_declarations"] != ["clique_in_one_chart", "atlas_cliqueFree", "realize"]:\n'
            '            raise ValueError("RootedAtlas audit names changed")\n'
            '        parsed["expected_declarations"] = ["W868.RootedAtlas." + n for n in parsed["expected_declarations"]]\n'
            '    return parsed'
        )
        text = once(text, '    return core.source_metadata(data, allowed_quoted_imports=(PROBLEM_MODULE,))', dispatch)
        if not args.fetch_mathlib_cache:
            text = once(text, '    run("mathlib-cache", ["lake", "exe", "cache", "get"])',
                        '    preflight["mathlib_cache_mode"] = "preloaded; download not invoked"')
        verifier_main.write_text(text)
        (verifier / "canonical-modules-manifest.json").write_bytes(manifest_bytes)
        command = [sys.executable, "-u", str(verifier_main)]
        result = subprocess.run(command, cwd=job, env=env, check=False)
        receipts = job / "receipts"
        if receipts.is_dir():
            provenance = {"manifest_sha256": sha(manifest_bytes), "launcher_sha256": sha(Path(__file__).read_bytes()),
                          "canonical_checker_sha256": m["verifier_sources"]["canonical_modules.py"],
                          "effective_checker_sha256": sha(verifier_main.read_bytes()),
                          "cache_mode": "fetch" if args.fetch_mathlib_cache else "preloaded",
                          "canonical_checker_exit_code": result.returncode}
            (receipts / "launcher.json").write_text(json.dumps(provenance, sort_keys=True, indent=2) + "\n")
        return result.returncode

if __name__ == "__main__":
    raise SystemExit(main())
