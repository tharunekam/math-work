"""Authenticate four GitHub Actions archives and their seven fresh Lean simplex declarations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

RUN = 47639742380
EVENT = "d939ebce757a9a5130c2928ee9a1d13f969e9628"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def authenticate(directory, group, meta, geometry, console):
    archive = directory / f"a{group}.zip"
    digest = sha(archive.read_bytes())
    assert archive.stat().st_size == meta["size_in_bytes"] and meta["digest"] == "sha256:" + digest
    with ZipFile(archive) as z:
        names = z.namelist()
        assert len(names) == len(set(names))
        entries = dict((p,h) for h,p in (s.split("  ",1) for s in z.read("SHA256SUMS").decode().splitlines()))
        assert set(entries) == set(names) - {"SHA256SUMS"}
        for path, h in entries.items():
            assert sha(z.read(path)) == h, path
        compiler = z.read("compiler.log").decode().strip()
        assert "version 4.33.1," in compiler and LEAN in compiler
        assert z.read("lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1"
        libs = json.loads(z.read("lake-manifest.json"))["packages"]
        assert [v["rev"] for v in libs if v["name"]=="mathlib"] == [MATHLIB]
        assert z.read("runner-event.txt").decode().splitlines() == [EVENT, str(RUN)]
        native = json.loads(z.read("verdict.json"))
        assert native == console and native["ok"] and native["verdict"] == "accepted"
        assert native["event"] == EVENT and int(native["run"]) == RUN
        assert native["roots"] == json.loads(z.read("roots.json"))
        request = json.loads(z.read("checker-inputs/request.json"))
        assert request["mathlib"] == MATHLIB and request["lean_commit"] == LEAN
        assert set(map(int,native["roots"])) == set(request["groups"][group])
        commands = json.loads(z.read("commands.json"))
        by_name = {v["label"]:v for v in commands}
        assert len(commands) == len(by_name)
        for cmd in commands:
            assert cmd["exit"] == 0 and entries[cmd["label"] + ".log"] == cmd["stdout_sha256"]
        modules = json.loads(z.read("modules.json"))
        warnings = {}
        for module,m in modules.items():
            assert m["ok"] and m["exit"] == 0
            for prop, path in (("source","sources/" + module + ".lean"),("object","objects/" + module + ".olean"),("log","module-" + module + ".log")):
                assert entries[path] == m[prop+"_sha256"]
            assert by_name["module-" + module]["command"][0] == "lean"
            diagnostics = [json.loads(x) for x in z.read("module-"+module+".log").decode().splitlines() if x.strip()]
            assert all(x["severity"] != "error" for x in diagnostics)
            if diagnostics:
                warnings[module] = [x.get("kind") for x in diagnostics]
        roots = {}
        for key, rec in native["roots"].items():
            n = int(key)
            name = "Root" + key
            dec = "W160TenRoot"+key+".sparse_root"
            assert rec["ok"] and rec["declaration"] == dec and set(rec["axioms"]) == AXIOMS
            logged = z.read("fresh-"+name+".log")
            assert sha(logged) == rec["fresh_stdout_sha256"]
            cmd = by_name["fresh-"+name]["command"]
            assert cmd[0] == "lean" and cmd[-1].endswith("/Fresh"+name+".lean")
            assert z.read("sources/Fresh"+name+".lean").decode().splitlines() == ["import "+name,"#check "+dec,"#print axioms "+dec]
            src = z.read("sources/"+ name +".lean").decode()
            partition = json.loads(z.read("partition-"+key+".json"))
            cell = partition["audit"]["canonical_root"]
            assert re.fullmatch(r"(?:cell|weights)\d+",cell)
            assert re.search(r"^theorem sparse_root : Good "+cell+r" :=",src,re.M)
            declared = re.search(r"^(?:private )?def "+ cell +r" : Array ℕ := #\[([0-9, ]+)\]$",src,re.M)
            assert declared and list(map(int,declared[1].split(","))) == geometry[n]
            assert logged.decode().splitlines() == [
                dec+" : W160TenCover.Good W160TenRoot"+key+"."+cell,
                "'"+dec+"' depends on axioms: [propext, Classical.choice, Quot.sound]"]
            assert entries["original-"+name+".lean"] == request["emitted"][key]["sha256"]
            assert not any(m.startswith(name+"Slice") or m==name for m in warnings)
            roots[key] = dict(command=cmd, exit=0, stdout=logged.decode(), declaration=dec,
                              root_cell=cell, source_sha256=modules[name]["source_sha256"],
                              object_sha256=modules[name]["object_sha256"], vertices_bound=10,
                              policy_replay=json.loads(z.read("replay-"+key+".log")))
        return dict(group=group, artifact=meta["id"], download_digest=digest, archive_bytes=archive.stat().st_size,
                    archive_members=len(names), commands_checked=len(commands), modules_checked=len(modules),
                    dependency_diagnostics=warnings, compiler=compiler, roots=roots)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory",type=Path)
    args = parser.parse_args()
    d = args.directory
    previous = read(d/"native-970.json")
    evidence = read(d/"logs.json")
    assert evidence["run_id"] == RUN and evidence["source_event"] == EVENT
    digests = {"polytope.json":"fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07",
               "triangulation.json":"b7d693f549af159b46e2eb4ae6bacf15313b8cc4a99ef73f549b92baa0e8f149"}
    for path,h in digests.items():
        assert sha((d/path).read_bytes()) == h
    poly = read(d/"polytope.json")
    tri = read(d/"triangulation.json")["simplices"]
    assert poly["scale"] == 60 and len(tri) == 1006
    words = [sum((256*x) << (14*i) for i,x in enumerate(point)) for point in poly["vertices"]]
    geometry = [[words[i] for i in row] for row in tri]
    result = []
    for i in range(4):
        meta, = [a for a in evidence["artifacts"] if a["name"].startswith(f"w160-bounded-subtrees-{i}-")]
        job, = [j for j in evidence["jobs"] if j["name"].endswith(f"(group {i})")]
        assert job["conclusion"] == "success"
        result.append(authenticate(d,i,meta,geometry,job["verdict"]))
    prior = set(previous["completed_ids"])
    assert len(prior) == previous["native_unique_complete"] == 970
    checked = {int(k) for rec in result for k in rec["roots"]}
    assert checked == {47,148,152,155,295,426,513} and checked & prior == {152}
    print(json.dumps(dict(run=RUN, event=EVENT, prior_count=len(prior), authenticated_count=len(checked | prior),
                          added=sorted(checked-prior), remaining=sorted(set(range(1006))-(prior|checked)),
                          original_compiler_run=True, geometry_sha256=digests, groups=result),indent=2))

if __name__ == "__main__":
    main()
