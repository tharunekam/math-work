"""Check the weighted Vega13 theorem using its two separately accepted native parents."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

WS = Path(os.environ.get("GITHUB_WORKSPACE", os.getcwd())).resolve()
OUT = WS / "parent-verdict"
FORMAL = WS / "formal"
HERE = Path(__file__).resolve().parent
HEAVY_HEAD = "28ee4644e1d4cb0d46ddf2972f57176011acee46"
LIGHT_HEAD = "4557631c7c6fbfc186defb9ea86e2956fcac00be"
PROOF = "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c"
FORK = "ef410961f6459cfd6e96d432b01d75a29b86fe0a"
HEAVY_RUN = 47512451845
LIGHT_RUN = 47513623053
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PARENT_TYPE = "OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.H1"
LIGHT_TYPE = "OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1"
HEAVY_TYPE = LIGHT_TYPE[:-1] + "2"
DECL = "Vega13Weighted.sparseHalf"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SHARE = "OMAReductions/R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1"
RED_SHA = "97c0641b4641363f839e3c34c8413d240203676da76c5b5e5c9c231cbf052695"
SOURCES = {SHARE: RED_SHA, "W110Whole": "074e2272b36c228c01d13d99819407ad9f26d5ede66df79cabc10f84f4b81661"}
MODULES = ("H1Cells", "H1CellAdditions", "H1Cell12", "H1Assembly", "H1After04", "H1After08", "H1Complete")

def need(condition, issue):
    if not condition:
        raise ValueError(issue)

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def write(path, record):
    path.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")

def member(z, name):
    matches = [i for i in z.infolist() if Path(i.filename).name == name]
    need(len(matches) == 1, f"missing or ambiguous {name}")
    return matches[0]

def get_original(pinned, request, role, run, head, name):
    entry = request[role]
    meta = pinned.api(f"/actions/runs/{run}")
    need(meta["head_sha"] == head and meta["id"] == run and
         meta["head_branch"] == "research/math-fleet/" + ("w110" if role == "heavy" else "w113"),
         f"wrong {role} run")
    if role == "heavy":
        need(meta["conclusion"] == "success", "the heavy producer must have passed")
    arts = [art for art in pinned.artifacts(run) if art["name"] == name and
            art["id"] == entry["artifact_id"] and art["digest"] == entry["zip_sha256"] and not art["expired"]]
    need(len(arts) == 1, f"original {role} artifact is unavailable")
    path = OUT / (role + ".zip")
    pinned.get_zip(arts[0], path)
    return path

def verify_light(pinned, verdict):
    need(verdict["verified"] is True and verdict["target"] == pinned.TARGET and
         verdict["type"] == LIGHT_TYPE and set(verdict["axioms"]) <= AXIOMS and
         verdict["proof_commit"] == PROOF and verdict["formal"] == pinned.FORMAL_REV and
         verdict["mathlib"] == pinned.MATHLIB and verdict["regime_upstream"] == pinned.BASE, "different H1 theorem or project")
    need(set(verdict["modules"]) == set(MODULES) and
         all(r["exit"] == 0 and re.fullmatch("[0-9a-f]{64}", r["source_sha256"]) and
             re.fullmatch("[0-9a-f]{64}", r["olean_sha256"]) for r in verdict["modules"].values()),
         "incomplete H1 assembly")
    need(set(verdict["regions"]) == {"0", "4", "8"}, "missing H1 regional object provenance")
    for region, row in verdict["regions"].items():
        need(row["target"] == f"W113Vega13.C{int(region):02}.solved" and set(row["axioms"]) <= AXIOMS
             and bool(row["verified_files"]), "wrong H1 regional theorem")
    return verdict

def heavy_objects(z, bindings, root, output):
    positive = json.loads(z.read(member(z, "positive.json")))
    compilation = json.loads(z.read(member(z, "compilation.json")))
    manifest = json.loads(z.read(member(z, "heavy-object-manifest.json")))
    need(positive["fork"] == FORK and positive["heavy_type"] == HEAVY_TYPE and
         positive["parent_conditional_on"] == LIGHT_TYPE and positive["reduction_sha256"] == RED_SHA and
         LEAN_COMMIT in positive["version"], "wrong heavy theorem or compiler")
    expected = {**SOURCES, **{k: v["module_sha256"] for k, v in bindings.items()}}
    need(set(bindings) == {f"W110Child{i}" for i in range(1,5)} and
         set(positive["axioms"]) == {"W110Vega13.pentagonHeavy", "W110Vega13.parent_of_pentagonLight"} and
         all(set(a) <= AXIOMS for a in positive["axioms"].values()), "missing heavy dependencies")
    need(manifest["source_sha256"] == expected and manifest["fork"] == FORK and
         manifest["original_reduction"] == RED_SHA and manifest["original_children"] ==
         [bindings[f"W110Child{i}"]["official_sha256"] for i in range(1,5)] and set(compilation) == set(expected),
         "wrong original heavy source or checkout")
    objects = manifest["files"]
    stems = {}
    for name, digest in expected.items():
        r = compilation[name]
        stem = "formal/" + (".lake/build/lib/lean/" if name == SHARE else "") + name
        need(r["exit"] == 0 and r["source_sha256"] == digest and
             objects[stem + ".olean"] == r["olean_sha256"], "unverified heavy module " + name)
        stems[stem] = name
    need(all(any(re.fullmatch(re.escape(stem) + r"\.(?:olean(?:\.[a-z]+)?|ilean|ir)", p)
                 for stem in stems) for p in objects), "unrelated retained object")
    archive = output / "heavy-objects.tar.zst"
    need(manifest["archive"] == archive.name, "unexpected archive path")
    with z.open(member(z, archive.name)) as src, archive.open("wb") as dst:
        shutil.copyfileobj(src, dst, 1 << 20)
    need(sha(archive) == manifest["archive_sha256"], "damaged heavy archive")
    decompress = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
    seen = set()
    try:
        with tarfile.open(fileobj=decompress.stdout, mode="r|") as t:
            for m in t:
                need(m.isfile() and m.name in objects and m.name not in seen, "unregistered heavy object")
                seen.add(m.name)
                tmp = output / "retained.tmp"
                with tmp.open("wb") as dst:
                    shutil.copyfileobj(t.extractfile(m), dst, 1 << 18)
                need(sha(tmp) == objects[m.name], "heavy object checksum")
                dest = root / m.name
                if dest.exists():
                    need(sha(dest) == objects[m.name], "conflicting checked object " + m.name)
                    tmp.unlink()
                else:
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    tmp.replace(dest)
    finally:
        decompress.stdout.close()
        rc = decompress.wait()
    need(rc == 0 and seen == set(objects), "incomplete heavy archive")
    archive.unlink()
    return {"fork": FORK, "archive_sha256": manifest["archive_sha256"], "modules": compilation,
            "files": objects, "axioms": positive["axioms"]}

def main(request):
    OUT.mkdir(exist_ok=True)
    helper = WS / "evidence/research/math-fleet/workers/w113/release/final/integrated.py"
    need(sha(helper) == "125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc",
         "changed H1 verifier")
    spec = importlib.util.spec_from_file_location("accepted_h1", helper)
    pinned = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pinned)
    light_zip = get_original(pinned, request, "light", LIGHT_RUN, LIGHT_HEAD, "w113-h1-integrated-" + LIGHT_HEAD)
    with zipfile.ZipFile(light_zip) as z:
        original = verify_light(pinned, json.loads(z.read(member(z, "full-H1-verdict.json"))))
    light_zip.unlink()
    heavy_zip = get_original(pinned, request, "heavy", HEAVY_RUN, HEAVY_HEAD,
                             "w110-heavy-closed-and-parent-" + HEAVY_HEAD)
    # The H1 producer retained regional objects and the seven upper object digests.
    # Re-elaborate only its seven small upper sources against its original regional objects.
    env = {**os.environ, "GITHUB_RUN_ID": str(LIGHT_RUN)}
    subprocess.run([sys.executable, "-S", str(helper), PROOF], env=env, check=True)
    replay = verify_light(pinned, read(WS / "integrated/full-H1-verdict.json"))
    need(replay["regions"] == original["regions"] and replay["axioms"] == original["axioms"] and
         all(replay["modules"][n]["source_sha256"] == original["modules"][n]["source_sha256"] for n in MODULES),
         "H1 original and replay do not agree")
    bindings = HERE / "source-bindings.json"
    need(sha(bindings) == "3287fb423ab5b431e977086dea5779a9bd290da1ae5215a8b1412733a8f8521d",
         "original heavy child bindings differ")
    with zipfile.ZipFile(heavy_zip) as z:
        heavy = heavy_objects(z, read(bindings), WS, OUT)
    heavy_zip.unlink()
    src = HERE / "Vega13Weighted.lean"
    need(sha(src) == "6932c1e7bd11ae3ee780c0bd0609d7430b984a062c31e54489c9c4263238fdd2", "wrong parent declaration")
    shutil.copyfile(src, FORMAL / src.name)
    cmd = ["lean", "-j1", "-DautoImplicit=false", "-o", "Vega13Weighted.olean", src.name]
    # Lake omits the project root from LEAN_PATH in some configurations.
    path = pinned.run("lake", "env", "sh", "-c", 'printf %s "$LEAN_PATH"', cwd=FORMAL)
    libs = pinned.run("lake", "env", "sh", "-c", 'printf %s "$LD_LIBRARY_PATH"', cwd=FORMAL)
    checked_env = {**os.environ, "LEAN_PATH": path + ":" + str(FORMAL), "LD_LIBRARY_PATH": libs}
    log = OUT / "Vega13Weighted.log"
    with log.open("w") as f:
        status = subprocess.run(cmd, cwd=FORMAL, env=checked_env, stdout=f, stderr=subprocess.STDOUT).returncode
    need(status == 0, "weighted Vega13 elaboration failed: " + log.read_text()[-2000:])
    trace = log.read_text()
    match = re.search(re.escape(DECL) + r"'? depends on axioms:\s*\[([^\]]*)\]", trace)
    if match:
        axioms = [s.strip() for s in match[1].split(",") if s.strip()]
    else:
        need(re.search(re.escape(DECL) + r"'? does not depend on any axioms", trace), "missing parent axiom trace")
        axioms = []
    need(set(axioms) <= AXIOMS, "foreign parent axiom")
    version = pinned.run("lean", "--version")
    need(LEAN_COMMIT in version, "wrong final Lean version")
    shutil.copyfile(src, OUT / src.name)
    shutil.copyfile(FORMAL / "Vega13Weighted.olean", OUT / "Vega13Weighted.olean")
    write(OUT / "verified.json", {"target": DECL, "type": PARENT_TYPE, "verified": True, "axioms": axioms,
          "exit": status, "command": cmd, "lean": version, "mathlib": pinned.MATHLIB, "formal": pinned.FORMAL_REV,
          "upstream": pinned.BASE, "source_sha256": sha(src), "olean_sha256": sha(OUT / "Vega13Weighted.olean"),
          "inputs": request, "producers": {"heavy": {"run": HEAVY_RUN, "head": HEAVY_HEAD},
          "light": {"run": LIGHT_RUN, "head": LIGHT_HEAD, "proof_commit": PROOF}},
          "heavy": heavy, "light_original": original, "light_replayed": replay})
    print(DECL, PARENT_TYPE, axioms, flush=True)

if __name__ == "__main__":
    main(read(Path(sys.argv[1])))
