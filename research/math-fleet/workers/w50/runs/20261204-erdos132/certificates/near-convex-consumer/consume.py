"""Build the all-but-one convex theorem from two independently verified stock workflow runs."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

WORK = Path(os.environ["GITHUB_WORKSPACE"])
REPO = "tharunekam/math-work"
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROVIDER_SOURCES = {
    "19fed62a92383e535b6237c97ab66aa61ca126197523f29d0040f150317c7c72": "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/f4d47a3d6b2669d176ee3e05ba47c4559a953984/proofs/erdos-132.R1.H1.R1.H3.lean",
    "c864a136a44554466cbd08e31c00201b96b61c649b1588560228175233b834c4": "https://raw.githubusercontent.com/uwe-schwarz/open-math-agents/7c4301714202b2599f152c6be982a301a6b3efed/proofs/erdos-132.R1.H1.R1.H3.lean",
}
RECEIPTS = WORK / "near-receipts"
RECEIPTS.mkdir(exist_ok=True)


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"]))


def receive(meta, destination):
    if meta["expired"]:
        raise ValueError(f"expired artifact {meta['id']}")
    with tempfile.TemporaryDirectory() as temporary:
        archive = Path(temporary) / "release.zip"
        with archive.open("wb") as output:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{meta['id']}/zip"], stdout=output, check=True)
        with archive.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if archive.stat().st_size != meta["size_in_bytes"] or meta["digest"] != "sha256:" + digest:
            raise ValueError("artifact size or digest mismatch")
        with zipfile.ZipFile(archive) as packed:
            for item in packed.infolist():
                if item.is_dir():
                    continue
                name = PurePosixPath(item.filename)
                if name.is_absolute() or ".." in name.parts or not re.fullmatch(r"[a-zA-Z0-9_./-]+", item.filename):
                    raise ValueError(f"unexpected archive path {name}")
                output = destination.joinpath(*name.parts)
                output.parent.mkdir(parents=True, exist_ok=True)
                with packed.open(item) as source, output.open("wb") as target:
                    shutil.copyfileobj(source, target)
    return {"id": meta["id"], "digest": meta["digest"], "name": meta["name"]}


def source_run(spec, workflow, branch):
    run = api(f"actions/runs/{int(spec['id'])}")
    if (run["conclusion"], run["head_sha"], run["path"].split("@")[0], run["head_branch"]) != (
        "success", spec["sha"], ".github/workflows/" + workflow, branch
    ):
        raise ValueError(f"wrong or incomplete source run {run['id']}")
    artifacts = api(f"actions/runs/{run['id']}/artifacts?per_page=100")["artifacts"]
    return {x["name"]: x for x in artifacts if not x["expired"]}, run["run_attempt"]


def one(directory, basename):
    matches = list(directory.rglob(basename))
    if len(matches) != 1:
        raise ValueError(f"expected one {basename}, found {matches}")
    return matches[0]


def execute(module, declarations, env, build):
    cmd = ["lean", "-j1", "-o", module + ".olean", module + ".lean"]
    result = subprocess.run(cmd, cwd=build, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (RECEIPTS / (module + ".log")).write_text(result.stdout)
    reports = {}
    for name in declarations:
        pattern = "'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matched = re.search(pattern, result.stdout)
        if matched:
            reports[name] = sorted({s.strip() for s in (matched[1] or "").split(",") if s.strip()})
    receipt = {"module": module, "command": cmd, "status": result.returncode, "declarations": reports,
               "source_sha256": hashlib.sha256((build / (module + ".lean")).read_bytes()).hexdigest()}
    (RECEIPTS / (module + ".json")).write_text(json.dumps(receipt, indent=2))
    if result.returncode or len(reports) != len(declarations) or any(set(s)-ALLOWED for s in reports.values()):
        print(result.stdout, flush=True)
        raise ValueError(f"{module} failed or has an unauthorized axiom")


def main():
    launch = json.loads((HERE / "launch.json").read_text())
    circle, attempt = source_run(launch["circle"], "w50-two-thirds-complete.yml", "evidence/erdos-132-w50-extreme-layer-count")
    provider, other = source_run(launch["provider"], "w50-convex-and-finite-sixteen.yml", "research/math-fleet/w50")
    cp, audit, pub = WORK / "saved-circle", WORK / "saved-receipt", WORK / "saved-provider"
    artifacts = [
        receive(circle[f"circle-complete-checkpoint-full-{attempt}"], cp),
        receive(circle[f"w50-complete-two-thirds-circle-{attempt}"], audit),
        receive(provider[f"w50-convex-lattice-stock-{other}"], pub),
    ]
    verdict = json.loads(one(audit, "verdict.json").read_text())
    agg = WORK / "aggregate-src" / os.environ["PACKET"] / "cocircular-two-thirds" / "aggregate"
    if verdict["status"] != "VERIFIED_COMPLETE" or verdict["independent_type_check"]["status"] != "passed":
        raise ValueError("independent circle verdict is incomplete")
    if verdict["manifest_sha256"] != hashlib.sha256((agg / "manifest.json").read_bytes()).hexdigest():
        raise ValueError("circle manifest mismatch")
    donor = one(pub, "ConvexRigidityPublished.lean")
    provider_hash = hashlib.sha256(donor.read_bytes()).hexdigest()
    if provider_hash not in PROVIDER_SOURCES:
        raise ValueError("unexpected external classification source")
    (RECEIPTS / "upstream.json").write_text(json.dumps({"sources": launch, "artifacts": artifacts,
        "version": subprocess.check_output(["lean","--version"],text=True).strip(),
        "source_commit": os.environ["GITHUB_SHA"], "convex_provider_sha256": provider_hash,
        "convex_provider_source": PROVIDER_SOURCES[provider_hash]},indent=2))
    for task in ["prepare", "providers"]:
        subprocess.run([sys.executable, str(agg / "grade.py"), task], check=True)
    build = WORK / "near-build"
    build.mkdir(exist_ok=True)
    released = WORK / "circle-aggregate"
    others = json.loads((released / "provider-paths.json").read_text())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, one(cp,"TwoThirdsCircle.olean").parent,
        one(pub,"ConvexRigidityPublished.olean").parent, released / "objects", *others, env["LEAN_PATH"]]))
    for module, names in [
        ("NearConvexCore", ["singleton_erase","two_rare_of_convex_core"]),
        ("NearConvexRigidity", ["convex_core","two_rare_almost_convex"]),
        ("NearConvexTwoExceptional", ["two_rare_even_two_outliers"]),
        ("NearConvexDiameterSites", ["diameter_site_exposed", "diameter_sites_extreme",
                                    "diameter_site_count", "two_rare_one_diameter_free",
                                    "two_rare_even_two_diameter_free"]),
    ]:
        shutil.copyfile(HERE.parent / "near-convex" / (module+".lean"), build / (module+".lean"))
        execute(module, ["Erdos132.NearConvex."+n for n in names], env, build)
    (RECEIPTS/"outcome.txt").write_text("VERIFIED: almost-convex, two exceptional sites, and physical diameter-free bounds\n")


if __name__ == "__main__":
    main()
