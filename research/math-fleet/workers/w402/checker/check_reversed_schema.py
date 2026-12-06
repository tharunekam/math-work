"""Check the structural reversal proof with its two finite pages as explicit hypotheses."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError("unexpected source boundary: " + old[:80])
    return source.replace(old, new, 1)


def check(worker, work):
    plan = json.loads((worker / "checker/reversed-six-clean.json").read_bytes())
    root = plan["prior_signed_reductions"][0]
    target, = plan["targets"]
    raw = (worker / target["source"]).read_bytes()
    prerequisite = (worker / root["source"]).read_bytes()
    if sha(raw) != target["sha256"] or sha(prerequisite) != root["sha256"]:
        raise ValueError("candidate or signed prerequisite differs")
    if target["distance"] != 6 or target["blob"] != "23775024e730a4b4f5f3a3334fbce32ac0756776":
        raise ValueError("the source version has changed")
    work.mkdir(parents=True, exist_ok=False)
    source = raw.decode()
    first_import, source = source.split("\n", 1)
    parent = Path(plan["prior_signed_reductions"][-1]["path"]).stem.replace(".", "_")
    if first_import != "import OMAReductions.R_" + parent:
        raise ValueError("unexpected registered import")

    shared = prerequisite.decode().split("\n", 1)[1].split("\nnamespace OMA.")[0]
    if shared.count("namespace Erdos64BoundedCycles") != 1 or shared.count("end Erdos64BoundedCycles") != 1:
        raise ValueError("incorrect signed helper range")
    (work / "SignedGraphCore.lean").write_text(shared, encoding="utf-8")
    start = source.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page0")
    stop = source.index("private theorem row_impossible", start)
    if source[start:stop].count("private theorem page") != 2:
        raise ValueError("unexpected ground proof pages")
    source = source[:start] + (
        "section\nvariable (page0 : Segment 0 1024) (page1 : Segment 1024 25)\n"
        "include page0 page1\n\n") + source[stop:]
    source = replace_once(source, "exact row_impossible G floor cap noCycle",
                          "exact row_impossible (page0 := page0) (page1 := page1) G floor cap noCycle")
    namespace = "Erdos64ShellCycles.ShellDistance6"
    source, public = source.split("\nend " + namespace + "\n")
    if not public.lstrip().startswith("theorem OMA.solution :"):
        raise ValueError("unexpected registered conclusion")
    source += "\nend\n\n"
    for name, index in (("discarded_example", 141), ("reversed_example", 142), ("ordinary_example", 1048)):
        source += ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"private theorem {name} : Good {index} := by decide +kernel\n\n")
    names = ["reversed_sound", "ordinary_step", "MarkedContext.exchange", "row_impossible", "complete",
             "discarded_example", "reversed_example", "ordinary_example"]
    source += "".join("#print axioms " + name + "\n" for name in names) + "end " + namespace + "\n"
    (work / "SymmetrySchema.lean").write_text("import SignedGraphCore\n" + source, encoding="utf-8")
    version = subprocess.check_output(["lean", "--version"]).decode().strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected compiler")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [str(Path(p).resolve()) for p in
                                                       env.get("LEAN_PATH", "").split(os.pathsep) if p])
    for module in ("SignedGraphCore", "SymmetrySchema"):
        cmd = ["lean", "-j1", "-o", module + ".olean", module + ".lean"]
        start = time.monotonic()
        with (work / (module+".log")).open("wb") as output:
            process = subprocess.run(cmd, cwd=work, env=env, stdout=output, stderr=subprocess.STDOUT)
        raw_log = (work / (module+".log")).read_bytes()
        log = raw_log.decode("utf-8", errors="replace")
        obj = work / (module+".olean")
        reports = {}
        for line in log.splitlines():
            match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
            if match:
                reports[match.group(1)] = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        expected = names if module == "SymmetrySchema" else []
        accepted = (process.returncode == 0 and obj.is_file() and "warning:" not in log
                    and len(reports) == len(expected)
                    and all(any(actual == want or actual.endswith("."+want) for actual in reports) for want in expected)
                    and all(set(vals) <= {"propext", "Classical.choice", "Quot.sound"} for vals in reports.values()))
        receipt = {"source_commit":os.environ["GITHUB_SHA"], "registered_source":target, "signed_core":root,
                   "module":module, "source_sha256":sha((work / (module+".lean")).read_bytes()),
                   "command":cmd, "version":version, "exit":process.returncode, "finite_page_assumptions":2,
                   "seconds":time.monotonic()-start, "stdout_sha256":sha(raw_log), "axioms":reports,
                   "olean_sha256":sha(obj.read_bytes()) if obj.is_file() else None, "accepted":accepted}
        (work / (module+".json")).write_text(json.dumps(receipt, indent=2)+"\n")
        print("W402_REVERSED_SCHEMA " + json.dumps(receipt), flush=True)
        print(log, flush=True)
        if not accepted:
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(check(*(Path(p).resolve() for p in sys.argv[1:])))
