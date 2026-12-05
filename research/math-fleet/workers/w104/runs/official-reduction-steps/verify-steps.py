"""Replay planned A401119 child proofs against the exact candidate parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(data, msg):
    if not data:
        raise ValueError(msg)


def write(path, record):
    path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")


def run(argv, here, env, log):
    with log.with_suffix(".stdout").open("wb") as stdout, log.with_suffix(".stderr").open("wb") as stderr:
        return subprocess.run(argv, cwd=here, env=env, stdout=stdout, stderr=stderr).returncode


def child(source, parent, checker, formal, directory, env, lint_only):
    directory.mkdir()
    item = {"file": "proofs/" + source.name, "source_sha256": sha(source), "accepted": False,
            "scope": "official checker replay with candidate parent",
            "canonical_prerequisite_landed": False, "upstream_public_verdict": False,
            "commands": [], "root_proved": False}
    try:
        m = re.fullmatch(r"oeis-a401119\.R([123])\.H([1234])\.lean", source.name)
        check(m and parent.name == "oeis-a401119.R" + m.group(1) + ".lean", "child does not belong to the checked parent")
        dest = checker / item["file"]
        dest.parent.mkdir(exist_ok=True)
        check(not dest.is_symlink() and (not dest.exists() or dest.read_bytes() == source.read_bytes()), "different child at checker path")
        dest.write_bytes(source.read_bytes())
        expected = {"file": item["file"], "type": "step", "theorem": "OMA.solution",
                    "imports": "OMAReductions.R_oeis_a401119_R" + m.group(1),
                    "target": "OMA.R_oeis_a401119_R" + m.group(1) + ".H" + m.group(2),
                    "prerequisite": "reductions/" + parent.name}
        argv = [sys.executable, "-I", "tools/lint.py", item["file"], "data/catalog.json"]
        rc = run(argv, checker, env, directory / "lint")
        item["commands"].append({"argv": argv, "exit_code": rc})
        lint = json.loads((directory / "lint.stdout").read_bytes())
        check(rc == 0 and lint.get("ok") is True, "child failed official lint")
        check(all(lint.get(k) == v for k, v in expected.items()), "unexpected child lint identity")
        item["lint_ok"] = True
        if lint_only:
            return True
        argv = ["bash", "tools/check.sh", item["file"], str(directory / "verdict.json")]
        rc = run(argv, checker, env, directory / "official-check")
        item["commands"].append({"argv": argv, "exit_code": rc})
        verdict = json.loads((directory / "verdict.json").read_bytes())
        item["official_verdict"] = verdict.get("verdict")
        check(rc == 0 and verdict.get("verdict") == "accepted" and verdict.get("ok"), "child not accepted by official checker")
        check(all(verdict.get(k) == v for k, v in expected.items()), "unexpected official child verdict identity")
        staged = formal / "OMAReductions" / ("R_oeis_a401119_R" + m.group(1) + ".lean")
        check(sha(staged) == sha(parent), "staged parent differs from the verified candidate")
        item.update(accepted=True, staged_parent_sha256=sha(staged))
        return True
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
        item["error"] = str(exc)
        return False
    finally:
        write(directory / "result.json", item)
        print(source.name, item.get("error", "lint passed" if lint_only else "upstream checker accepted under staged candidate"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--parent", required=True, type=Path)
    p.add_argument("--parent-verifier", required=True, type=Path)
    p.add_argument("--proofs", required=True, type=Path)
    p.add_argument("--checker", required=True, type=Path)
    p.add_argument("--results", required=True, type=Path)
    p.add_argument("--formal", type=Path)
    p.add_argument("--lint-only", action="store_true")
    a = p.parse_args()
    parent, pv, checker, results = (p.resolve() for p in [a.parent, a.parent_verifier, a.checker, a.results])
    results.mkdir(parents=True, exist_ok=True)
    if any(results.iterdir()):
        p.error("select a new, empty results directory")
    sources = sorted(a.proofs.resolve().glob("oeis-a401119.R*.H*.lean"))
    record = {"scope": "private reproduction with a provisional parent", "official_publication": False,
              "canonical_prerequisite_landed": False, "root_proved": False, "parent_file": parent.name,
              "candidate_parent_sha256": sha(parent), "mode": "lint_only" if a.lint_only else "official_checker_replay",
              "children_requested": [s.name for s in sources], "all_requested_passed": False}
    try:
        check(1 <= len(sources) <= 4, "expected one to four individual child proofs")
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))}
        formal = a.formal.resolve() if a.formal else None
        if formal:
            env["OMA_FC"] = str(formal)
        cmd = [sys.executable, "-I", str(pv), str(parent), "--checker", str(checker), "--results", str(results / "parent")]
        if a.lint_only:
            cmd += ["--lint-only"]
        else:
            check(formal is not None, "--formal is required for a kernel replay")
            cmd += ["--formal", str(formal)]
        rc = run(cmd, checker, env, results / "parent-build")
        parent_result = json.loads((results / "parent" / "result.json").read_bytes())
        check(rc == 0 and (parent_result.get("lint_ok") if a.lint_only else parent_result.get("accepted")),
              "parent failed: see parent/result.json")
        check(parent_result["sha256"] == sha(parent), "unexpected parent digest")
        record.update(checker=parent_result["checker"], formal=parent_result["formal"], evidence_commit=os.environ.get("GITHUB_SHA"))
        outcomes = [child(s, parent, checker, formal, results / s.stem, env, a.lint_only) for s in sources]
        record["all_requested_passed"] = all(outcomes)
        return 0 if all(outcomes) else 1
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
        record["error"] = str(exc)
        return 1
    finally:
        write(results / "result.json", record)
        print(json.dumps(record, indent=2))


if __name__ == "__main__":
    sys.exit(main())
