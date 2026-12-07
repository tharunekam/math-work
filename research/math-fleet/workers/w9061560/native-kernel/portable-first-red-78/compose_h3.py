"""Compose the seven original Green H3 seed proofs after the four new checks pass."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
import zipfile

RUN = 47772444933
REV = "2faa781b90a4073d6af5dd44ae748a36e3e9cd18"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE = "3fad193facd5772089fb5b3c594311c0370a845c"
JOBS = {4: 146471792978, 6: 146471792753, 9: 146471793066, 11: 146471793094}
BASELINES = {"first-red80-kernel.tar.gz": "606a2cbd14fc95dcffd248dff9a7e0088b3170c9d978ebf09a804331dc506b8f",
             "all-initial-evens-blue-kernel.tar.gz": "9e74e98b3eb011c67db97203b863879eed16c3328f4cc1a7ba6e62b2f982ae51"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
ROOT = "H3GeometricJoin"
THEOREM = "OMA.GreenP110Replay.H3_from_geometry"


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path]))


def checked_write(path, data):
    if path.exists():
        need(path.read_bytes() == data, "Disagreeing input " + path.name)
    else:
        path.write_bytes(data)


def import_probe(path):
    return {n for line in re.findall(r"^import\s+([^\n]+)", path.read_text(), re.M) for n in line.split()
            if n not in {"Init", "Std", "Lean"} and not n.startswith(("Init.", "Std.", "Lean."))}


def merge_compiled(bundle, summary, reports, source_files, work, built):
    members = bundle.getmembers()
    names = {m.name for m in members}
    need(len(names) == len(members) and len(reports) == summary["modules"] == len(source_files),
         "Incomplete compiled module set")
    for name, source in source_files.items():
        need(NAME.fullmatch(name) and name in reports, "Invalid original module")
        report = reports[name]
        need(report["module"] == name and report["status"] == 0 and not report["stderr"].strip() and
             sha(source) == report["source_sha256"] and name + ".olean" in names,
             "Original source or receipt mismatch " + name)
        need(all(set(a) <= ALLOWED for a in report["axioms"].values()), "Original axiom overflow")
        checked_write(work / (name + ".lean"), source)
    for member in members:
        name, ext = member.name.split(".", 1)
        need(member.isfile() and name in source_files and
             ext in {"olean", "olean.private", "olean.server", "ir"}, "Unexpected compiled member")
        data = bundle.extractfile(member).read()
        if ext == "olean":
            need(sha(data) == reports[name]["olean_sha256"], "Original object mismatch " + name)
        checked_write(work / member.name, data)
    built.update(source_files)


def main():
    here = Path(__file__).resolve().parent
    store = here.parent / "window-profiles"
    work, output = (Path(p).resolve() for p in sys.argv[1:3])
    work.mkdir()
    output.mkdir()
    pins = json.loads(Path(sys.argv[3]).read_bytes())
    need(set(pins) == {str(i) for i in JOBS}, "Four actual original artifacts required")
    run = api(f"actions/runs/{RUN}")
    need((run["head_sha"], run["run_attempt"], run["conclusion"]) == (REV, 1, "success"), "Incomplete original run")
    response = api(f"actions/runs/{RUN}/attempts/1/jobs?per_page=100")
    jobs = {j["id"]: j for j in response["jobs"]}
    need(set(jobs) == set(JOBS.values()) and response["total_count"] == len(JOBS), "Original jobs")
    cmd = ["lean", "-j1", "-DwarningAsError=true"]
    need(subprocess.check_output(["lean", "--githash"], text=True).strip() == LEAN, "Compiler commit")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    need("version 4.33.1," in version, "Compiler version")
    built = set()
    sources = {}
    for i, job_id in JOBS.items():
        pin = pins[str(i)]
        need(set(pin) == {"id","sha256"} and type(pin["id"]) is int and pin["id"] > 0 and
             re.fullmatch(r"[0-9a-f]{64}",pin["sha256"]), "Invalid original artifact binding")
        job = jobs[job_id]
        need((job["name"], job["status"], job["conclusion"]) ==
             (f"H3 geometric profile {i}", "completed", "success"), "Original profile did not pass")
        meta = api(f"actions/artifacts/{pin['id']}")
        need(meta["id"] == pin["id"] and not meta["expired"] and meta["workflow_run"]["id"] == RUN and
             meta["workflow_run"]["head_sha"] == REV and meta["name"] == f"w9061560-H3-geometric-{i}-{REV}-1"
             and meta["digest"] == "sha256:" + pin["sha256"], "Original artifact did not match")
        path = output / f"profile-{i}.zip"
        with path.open("wb") as out:
            subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{pin['id']}/zip"],stdout=out,check=True)
        need(path.stat().st_size == meta["size_in_bytes"] and file_sha(path) == pin["sha256"], "Original ZIP digest")
        with zipfile.ZipFile(path) as z:
            entries = z.namelist()
            need(len(set(entries)) == len(entries), "Duplicate original ZIP member")
            summary = json.loads(z.read("summary.json"))
            need(summary["workflow_commit"] == REV and summary["status"] == "PASSED" and summary["profile"] == i and
                 summary["source_git_blob"] == SOURCE and summary["compiler"] == version, "Wrong profile summary")
            current = {Path(n).stem:z.read(n) for n in entries if re.fullmatch(r"source/[A-Za-z][A-Za-z0-9_]*\.lean",n)}
            reports = {n:json.loads(z.read(n + ".json")) for n in current}
            with z.open("compiled-modules.tar.gz") as stream, tarfile.open(fileobj=stream,mode="r:gz") as bundle:
                merge_compiled(bundle,summary,reports,current,work,built)
        sources[str(i)] = {"original_job":job_id,"artifact":meta["id"],"sha256":pin["sha256"],"summary":summary}
        path.unlink()
    root, theorem = ROOT, THEOREM
    join_sha = "6f100f5361e78e8ebdb56a8cd1b292e8850489a428f27d3b34dad0a84c11b99d"
    if len(sys.argv) == 5:
        original = Path(sys.argv[4]).read_bytes()
        need(sha(original) == "c83bb34355cf7b695322f14025677319ef513ff5c494c27a427d1f4d090fabfa",
             "Original three-profile concrete proof source")
        isolated = original.replace(b"OMA.", b"OMT.")
        need(len(isolated) == 511868 and sha(isolated) ==
             "ac143c2935556c73c383cb6c992d2657c0c0146fe5ba3a8f9ba130223289a2bb",
             "Only the 54 module namespace references may change")
        # Compile the concrete proof namespaces independently. Every declaration
        # still comes from the original source, with only its module prefix changed.
        profiles = (12, 13, 14)
        prefix = b"OMT.W315FirstRed.Window.Fast.HuffmanProfile"
        start, end = {}, {}
        for profile in profiles:
            name = prefix + str(profile).encode("ascii")
            opening, closing = b"namespace " + name + b"\n", b"end " + name + b"\n"
            need(isolated.count(opening) == 1 and isolated.count(closing) == 1,
                 "A concrete profile namespace moved")
            start[profile] = isolated.index(opening)
            end[profile] = isolated.index(closing, start[profile]) + len(closing)
        checked_write(work / "GreenTerminalBasis.lean", isolated[:start[12]])
        for left, right in zip(profiles, profiles[1:]):
            need(not isolated[end[left]:start[right]].strip(), "Unbound declaration between profiles")
        pieces = {}
        for profile in profiles:
            body = isolated[start[profile]:end[profile]]
            unit = (b"prelude\nimport GreenTerminalBasis\nset_option exponentiation.threshold 1024\n\n"
                    + body + b"\n#print axioms " + prefix + str(profile).encode("ascii") + b".closed\n")
            checked_write(work / f"GreenTerminalP{profile}.lean", unit)
            pieces[str(profile)] = {"concrete_bytes": len(body), "source_sha256": sha(unit)}
        imports = b"prelude\n" + b"".join(
            f"import GreenTerminalP{profile}\n".encode("ascii") for profile in profiles) + b"set_option exponentiation.threshold 1024\n\n"
        checked_write(work / "GreenTerminalIsolated.lean", imports + isolated[end[14]:])
        sources["12,13,14"] = {"original_sha256": sha(original), "isolated_sha256": sha(isolated),
                               "source_bytes": len(original), "independently_replayed_windows": 277614,
                               "independent_compilation_units": pieces}
        root, theorem = "H3TerminalJoin", "OMA.GreenP110Replay.H3_from_terminal_profiles"
        join_sha = "392c24346e73e5f960f89d5e3be6a52558a4b7962cf8ada564902bdcc6c8329d"
    else:
        need(len(sys.argv) == 4, "Expected three arguments and an optional original terminal proof")
        # The first-red 82 plan is fully determined, including all 364 module names and the original tree SHA.
        # The preceding Linux progress archive contains source and receipts for 358 modules of that plan.
        p82 = output / "first-red82"
        p82src = output / "first-red82-work"
        subprocess.run([sys.executable, str(here / "check.py"), p82src, p82, "13"],check=True)
        s82=json.loads((p82/"summary.json").read_bytes())
        current={p.stem:p.read_bytes() for p in (p82/"source").glob("*.lean")}
        reports={n:json.loads((p82/(n+".json")).read_bytes()) for n in current}
        need(s82["status"]=="PASSED" and s82["source_git_blob"]==SOURCE and s82["trace_nodes"]==163697 and
             s82["theorem"]=="OMA.GreenP110Replay.FirstRed82_seed", "First-red 82 endpoint")
        with tarfile.open(p82/"compiled-modules.tar.gz","r:gz") as bundle:
            merge_compiled(bundle,s82,reports,current,work,built)
        sources["13"]=s82
        for filename, expected in BASELINES.items():
            package=store/filename
            need(file_sha(package)==expected, "Original baseline source archive")
            with tarfile.open(package) as bundle:
                baseline=json.load(bundle.extractfile("manifest.json"))
                for name, item in baseline["modules"].items():
                    need(NAME.fullmatch(name), "Invalid baseline name")
                    data=bundle.extractfile(name+".lean").read()
                    need(sha(data)==item["source_sha256"],"Baseline source mismatch")
                    checked_write(work/(name+".lean"),data)
                sources[str(baseline["first_red_profile"])]={"sha256":expected,"theorem":baseline["theorem"],
                                                            "modules":baseline["checked_module_count"]}
    join=(here/(root+".lean")).read_bytes()
    need(sha(join)==join_sha,"Composed theorem changed")
    checked_write(work/(root+".lean"),join)
    modules={p.stem:p for p in work.glob("*.lean")}
    dependencies={n:import_probe(p) for n,p in modules.items()}
    need(all(deps <= modules.keys() for deps in dependencies.values()),"Incomplete imported source closure")
    env=dict(os.environ,LEAN_PATH=str(work))
    remaining=set(modules)-built
    logdir=output/"new-checks"
    logdir.mkdir()
    def compile_one(n):
        t=time.monotonic()
        command=cmd+["-o",n+".olean",n+".lean"]
        p=subprocess.run(command,cwd=work,env=env,capture_output=True,text=True)
        result={"module":n,"command":command,"exit_status":p.returncode,"seconds":time.monotonic()-t,
                "source_sha256":file_sha(modules[n]),"stdout":p.stdout,"stderr":p.stderr}
        (logdir/(n+".json")).write_text(json.dumps(result,indent=2)+"\n")
        need(p.returncode==0 and not p.stderr.strip(),"Failed module "+n+str(result))
        pattern=r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        matches=list(re.finditer(pattern,p.stdout))
        count=len(re.findall(r"^#print\s+axioms\s+",modules[n].read_text(),re.M))
        need(not re.sub(pattern,"",p.stdout).strip() and len(matches)==count,"Incomplete clean audit "+n)
        axioms={m[1]:[x.strip() for x in (m[2] or "").split(",") if x.strip()] for m in matches}
        need(len(axioms)==len(matches) and all(set(xs)<=ALLOWED for xs in axioms.values()),"Unapproved axiom "+n)
        if n==root:
            need(theorem in axioms,"Missing exact composed H3 declaration")
        result.update(axioms=axioms,olean_sha256=file_sha(work/(n+".olean")))
        (logdir/(n+".json")).write_text(json.dumps(result,indent=2)+"\n")
    tasks={}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while remaining or tasks:
            for n in sorted(remaining):
                if len(tasks)==3:break
                if dependencies[n]<=built:
                    remaining.remove(n)
                    tasks[pool.submit(compile_one,n)]=n
            need(tasks,"Cyclic or missing compilation dependency")
            done,_=wait(tasks,return_when=FIRST_COMPLETED)
            for t in done:
                t.result()
                built.add(tasks.pop(t))
    result={"status":"PASSED","target":theorem,"role":"H3","source_git":SOURCE,"compiler":version,
            "original_profiles":sources,"modules":len(modules),"final":json.loads((logdir/(root+".json")).read_bytes())}
    (output/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result["final"]),flush=True)


if __name__ == "__main__":
    main()
