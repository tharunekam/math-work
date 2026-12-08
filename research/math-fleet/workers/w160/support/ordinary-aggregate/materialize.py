"""Materialize the 991 ordinary source units, with authenticated bounded source replacements."""
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

ROOT = Path.cwd()
EVIDENCE = ROOT / "evidence"
WORKER = EVIDENCE / "research/math-fleet/workers/w160"
PROV = WORKER / "verification/ordinary-991-provenance"
OUT = ROOT / "bundle"
SRC = OUT / "sources"
SUPPORT = Path(__file__).resolve().parent
SHARDS = 12
sha = lambda b: hashlib.sha256(b).hexdigest()


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def dependencies(source, names):
    imports = set()
    for line in source.splitlines():
        clean = line.split("--", 1)[0].strip()
        if clean.startswith("import "):
            imports.update(clean.split()[1:])
    return sorted(imports & names)


def fetch_archive(meta, dest):
    url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{meta['id']}/zip"
    # curl strips the authorization header on a redirect to a different origin.
    run(["curl", "-fsSL", "--retry", "3", "--max-time", "300", "-H", "@-",
         "-H", "Accept: application/vnd.github+json", "-o", str(dest), url], input=("Authorization: Bearer "+os.environ["GH_TOKEN"]+"\n").encode())
    assert dest.stat().st_size == meta["size_in_bytes"]
    assert "sha256:"+sha(dest.read_bytes()) == meta["digest"]


def main():
    SRC.mkdir(parents=True)
    manifest = json.loads((PROV/"origins.json").read_bytes())
    modules = json.loads((PROV/"modules.json").read_bytes())
    revs = sorted({p["ref"] for p in manifest["pins"].values()})
    run(["git","-C",str(EVIDENCE),"fetch","--no-tags","--depth=1","--filter=blob:none","origin",*revs])
    run(["node",str(PROV/"materialize.mjs"),str(EVIDENCE),str(SRC)])
    run(["node",str(PROV/"check-vertices.mjs"),str(EVIDENCE),str(SRC)])
    original = {n:sha((SRC/(n+".lean")).read_bytes()) for n in modules["modules"]}
    roots = {row["id"] for row in manifest["rows"]}
    assert len(roots) == 991 and set(range(1006))-roots == set(manifest["geometry_ids"])
    records = json.loads((SUPPORT.parent/"native-archive-reconciliation-20261208"/"archive-run-records.json").read_bytes())
    overlays = {}
    for record in records:
        for group in record["groups"]:
            tmp = ROOT/"overlay.zip"
            fetch_archive(group["artifact"],tmp)
            with ZipFile(tmp) as z:
                assert json.loads(z.read("verdict.json")) == group["verdict"]
                for key, native in group["verdict"]["roots"].items():
                    assert native["ok"] and native["declaration"] == f"W160TenRoot{key}.sparse_root"
                    assert set(native["axioms"]) == {"Classical.choice","propext","Quot.sound"}
                    name = "Root"+key
                    expected = original[name]
                    assert sha(z.read(f"original-{name}.lean")) == expected
                    replace = json.loads(z.read(f"partition-{key}.json"))["order"]
                    assert replace[-1] == name and all(re.fullmatch(name+r"Slice\d+", x) for x in replace[:-1])
                    assert name not in overlays
                    for module in replace:
                        raw = z.read("sources/"+module+".lean")
                        (SRC/(module+".lean")).write_bytes(raw)
                    overlays[name] = dict(original_source_sha256=expected, fresh_run=record["id"],
                                          artifact=group["artifact"]["id"], replacement_modules=replace)
            tmp.unlink()
    (OUT/"overlays.json").write_text(json.dumps(overlays, indent=2)+"\n")
    common = ["Interpolation","Midpoint","TenPacket","TenMeaning","TenCover","TenSymmetry","TenSigned","TenCones"]
    assert set(common) == set(manifest["shared_sources"])
    names = {p.stem for p in SRC.glob("*.lean")}
    imports = {m:dependencies((SRC/(m+".lean")).read_text(),names) for m in names}
    available = set()
    for m in common:
        assert set(imports[m]) <= available
        available.add(m)
    pending = sorted(names-available)
    order = []
    while pending:
        ready = [m for m in pending if set(imports[m]) <= available]
        if not ready:
            raise ValueError("cyclic source imports")
        order.extend(ready); available.update(ready)
        pending = [m for m in pending if m not in available]
    def unit(m):
        q = re.fullmatch(r"(Root\d+)Slice\d+",m)
        return q[1] if q else m
    units = defaultdict(list)
    for m in order:
        units[unit(m)].append(m)
    depth = {}
    def discover(k):
        if k not in depth:
            deps = {unit(q) for m in units[k] for q in imports[m] if q not in common and unit(q)!=k}
            depth[k] = 1 + max((discover(q) for q in deps),default=-1)
        return depth[k]
    for k in units:
        discover(k)
    sizes = [0]*SHARDS
    groups = [[] for _ in sizes]
    for k in sorted((v for v in units if depth[v]==0),
                    key=lambda x:(-sum((SRC/(m+".lean")).stat().st_size for m in units[x]),x)):
        i = min(range(SHARDS),key=lambda j:(sizes[j],j))
        groups[i].extend(units[k])
        sizes[i] += sum((SRC/(m+".lean")).stat().st_size for m in units[k])
    later = [m for m in order if depth[unit(m)]>0]
    flat = [m for group in groups for m in group] + later
    assert len(flat)==len(set(flat)) and set(flat)==names-set(common)
    for i,group in enumerate(groups):
        local = set(common)
        for m in group:
            assert set(imports[m]) <= local
            local.add(m)
    plan = dict(common=common, groups=groups, later=later, roots=sorted(roots), imports=imports,
                source_sha256={m:sha((SRC/(m+".lean")).read_bytes()) for m in sorted(names)})
    (OUT/"plan.json").write_text(json.dumps(plan, sort_keys=True)+"\n")
    print(json.dumps(dict(ordinary=len(roots), overlays=len(overlays), groups=[len(g) for g in groups],
                          dependent=len(later), sources=len(names))))


if __name__ == "__main__":
    main()
