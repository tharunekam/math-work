"""Independently audit the original upstream-pinned cutoff-139 Actions artifact."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json
import re

here = Path(__file__).resolve().parent
archive = here / "original.zip"
original = here.parent / "cutoff139.zip"
digest = lambda data: sha256(data).hexdigest()
evidence = "c57e8b0efd6e79d121c310bbee4a69de0e657a4f"
want = "a2ad252b9fa43b8e0c20abcf9060ce34c76ca610c362484b27e222d93d88d004"
assert digest(archive.read_bytes()) == want
assert digest(original.read_bytes()) == "11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2"
run = json.loads((here / "run.json").read_bytes())
job = json.loads((here / "jobs.json").read_bytes())["jobs"][0]
assert run["id"] == 47679144072 and job["id"] == 146175845054
assert run["head_sha"] == evidence and run["conclusion"] == job["conclusion"] == "success"
assert all(step["conclusion"] == "success" for step in job["steps"])
with ZipFile(archive) as z, ZipFile(original) as user_input:
    assert z.testzip() is None
    assert len(z.namelist()) == len(set(z.namelist()))
    read = z.read
    data = lambda n: json.loads(read(n))
    assert read("evidence-commit.txt").decode().strip() == evidence
    assert read("formal-commit.txt").decode().strip() == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    version = read("lean-version.txt").decode().strip()
    assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    packages = dict(re.findall(r"^(\w+)\t([0-9a-f]{40})$", read("packages.tsv").decode(), re.M))
    assert packages["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    contract = data("contract.json")
    assert contract == json.loads(user_input.read("contract.json")) == data("sources/declarations.json")
    assert data("source-report.json") == data("source-repeat.json")
    schedule = data("schedule.json")
    modules = read("sources/modules.txt").decode().splitlines()
    assert modules == user_input.read("sources/modules.txt").decode().splitlines()
    assert len(modules) == len(set(modules)) == 1500 and set(modules) == set(schedule["dependencies"])
    commands = data("commands.json")
    assert [r["module"] for r in commands] == modules
    assert data("success.json") == {"modules": 1500, "exit": 0, "theorems": 118}
    seen, leaves, axiom_count = set(), set(), 0
    for row in commands:
        name = row["module"]
        path = f"sources/{name}.lean"
        src = read(path)
        assert src == user_input.read(path) and digest(src) == row["source_sha256"], name
        assert not re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b", src), name
        assert row["exit"] == 0 and re.fullmatch(r"[0-9a-f]{64}", row["olean_sha256"]), name
        cmd = row["command"]
        assert cmd[:3] == ["lean", "-j1", "-DwarningAsError=true"] and cmd[-1].endswith("/" + name + ".lean")
        assert data(f"units/{name}/commands.json") == [row]
        state = data(f"units/{name}/success.json")
        assert state == {"modules": 1, "exit": 0, "theorems": len(row["axioms"])}, name
        assert set(schedule["dependencies"][name]) <= seen, name
        seen.add(name)
        log = read(f"units/{name}/{name}.log").decode()
        assert not any(bad in log for bad in ("error:", "warning:", "sorryAx", "declaration uses 'sorry'")), name
        assert set(row["axioms"]) == set(contract.get(name, [])), name
        for theorem, dependencies in row["axioms"].items():
            assert set(dependencies) <= {"Classical.choice", "Quot.sound", "propext"}, theorem
            m = re.search(r"^'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
            assert m and set(m[1].split(", ")) == set(dependencies), theorem
            axiom_count += 1
        if re.fullmatch(r"Kernel139P\d{3}L\d+", name):
            names = re.findall(rb"^theorem (\w+) : BlockedFromPrimes ", src, re.M)
            assert names and len(names) == len(set(names)) and leaves.isdisjoint(names), name
            leaves.update(names)
    assert len(leaves) == 16502 and axiom_count == 118
    top = commands[-1]
    assert top["module"] == "Exact139" and set(top["axioms"]) == {"Fleet687.Exact139.exact_on_interval"}
    statement = "theorem exact_on_interval {x : ℕ} (lo : 139 ≤ x) (hi : x ≤ 148) : Erdos687.Y x = 413"
    assert statement + " := by" in read("sources/Exact139.lean").decode()
    result = {"status": "KERNEL_ACCEPTED_STRICT", "registered_root_proved": False, "statement": statement,
              "run": run["id"], "job": job["id"], "workflow_head": evidence, "completed": job["completed_at"],
              "artifact": 16019622895, "artifact_sha256": want, "artifact_bytes": archive.stat().st_size,
              "source_archive_sha256": digest(original.read_bytes()), "kernel": version,
              "mathlib": packages["mathlib"], "formal_conjectures": read("formal-commit.txt").decode().strip(),
              "modules": len(modules), "weighted_leaves": len(leaves), "audited_axiom_reports": axiom_count,
              "endpoint": top, "original_stdout": read("units/Exact139/Exact139.log").decode(),
              "checker_blob": schedule["checker_blob"], "release_scope": "Exact finite interval in the checked formal-conjectures definition of Erdos687.Y."}
    (here / "verified.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False), flush=True)
