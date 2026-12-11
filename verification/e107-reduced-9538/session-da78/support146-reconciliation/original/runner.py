#!/usr/bin/env python3
"""Verify 146 fixed E107 numerical refutations in their original databases.

Rebuild and independently replay the 54 immutable prerequisites. Compile the
new modules and a fixed original-signature contract with warnings fatal. Replay
the contract and its complete import closure from a fresh kernel environment.
This is a research check. It makes no registered theorem submission.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import traceback

SESSION = "sess-20261210-0037-a639"
PACKET = "verification/e107-reduced-9538/session-a639/support/"
RUNTIME = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
FROZEN = "ddec13d33805301c9c8eb07ee3b8b56e9f60dc1f"
CHECKPOINT = "49de4585bfffd03b6520443652d4edea02e9cf0f"
REQUEST_SHA = "d8bf8b81deb91221ab5e0601c972104a8e60e3cd89248a10f88eea658ee3895e"
MODULES = ["ChunkCore"] + ["Block" + str(i) for i in range(49)] + [
    "Symbolic", "Bridge", "BoundCore", "CopyCore", "E107SupportCoreA639", "E107SupportShortA639"]
CORE, TARGET = MODULES[-2:]
CONTRACT = TARGET + "Contract"
AUDIT = TARGET + "Audit"
NAMES = ["E107SupportA639.finalize", "E107SupportA639.lift", "E107SupportShortA639.refuted", "E107SupportShortA639Contract.refuted"]
FLAGS = ["--root=.", "-j1", "-s65536", "-M3500", "-DElab.async=false",
         "-DwarningAsError=true", "--json"]
BINDERS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
FIXED = """import E107SupportShortA639

namespace E107SupportShortA639Contract

/-- Each listed case uses the original projection and unit lookup. -/
theorem refuted : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 50, 54, 60, 61, 62, 63, 75, 78, 80, 84, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 195, 196, 197, 198, 200, 204, 209, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 345, 346, 347, 348, 354, 444, 453, 465, 510, 513, 530, 534, 560, 563, 564, 570, 571, 572, 573, 576, 578, 585, 586, 587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 915, 916, 917, 918, 919, 920, 924, 963, 975] : List Nat), E107Copy91.Refuted i :=
  E107SupportShortA639.refuted

end E107SupportShortA639Contract
"""

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def clean(source):
    # Elide nested comments and escaped string literals, including packed data.
    i, depth, out = 0, 0, []
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
            out.append(" ")
        elif depth:
            if source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            i += 1
            out.append(" ")
            while i < len(source) and source[i] != '"':
                if source[i] == "\\":
                    i += 1
                i += 1
            need(i < len(source), "unterminated string")
            i += 1
        else:
            out.append(source[i])
            i += 1
    need(depth == 0, "unterminated comment")
    return "".join(out)

def screen(raw, name, expected):
    code = clean(raw.decode())
    need(not re.search(r"\b(?:sorry|admit|axiom|opaque|unsafe|partial|native_decide|"
                       r"run_tac|implemented_by|initialize|elab|macro|syntax|extern|"
                       r"skipKernelTC|trustCompiler)\b|#\s*(?:eval|exec)", code),
         "unexpected proof bypass or unsupported declaration in " + name)
    need(not re.search(r"\bset_option\s+(?:warningAsError|Elab\.async|"
                       r"autoImplicit|relaxedAutoImplicit)\b", code), "strictness override")
    imports = re.findall(r"(?m)^[ \t]*import[ \t]+([A-Za-z0-9_.]+)[ \t]*$", code)
    need(imports == expected and len(imports) == len(re.findall(r"\bimport\b", code)),
         "imports differ in " + name)
    return imports

def parse_axioms(name, text):
    line = text.strip()
    if line == "'" + name + "' does not depend on any axioms":
        return []
    m = re.fullmatch(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", line)
    need(m, "missing named axiom report for " + name)
    items = sorted(s.strip() for s in m[1].split(",") if s.strip())
    need(set(items) <= APPROVED, "disallowed dependency in " + name)
    return items

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-root", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    root, dest = Path.cwd().resolve(), args.results.resolve()
    project = dest / "project"
    project.mkdir(parents=True, exist_ok=False)
    streams = dest / "streams"
    streams.mkdir()
    lean = args.lean_root.resolve() / "bin" / "lean"
    checker = lean.with_name("leanchecker")
    env = dict(os.environ, LEAN_PATH=str(project), LEAN_NUM_THREADS="1")
    rec = dict(kind="e107_support", session=SESSION, indices=[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 50, 54, 60, 61, 62, 63, 75, 78, 80, 84, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 195, 196, 197, 198, 200, 204, 209, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 345, 346, 347, 348, 354, 444, 453, 465, 510, 513, 530, 534, 560, 563, 564, 570, 571, 572, 573, 576, 578, 585, 586, 587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 915, 916, 917, 918, 919, 920, 924, 963, 975], state="pending",
               registered_problem_solved=False, official_checker_run=False,
               external_verifier=False, source_checkpoint=CHECKPOINT,
               foundation_checkpoint=FROZEN, compiler_flags=FLAGS, new_flags=BINDERS,
               replay_scope="54 original modules replayed from their imports and the complete final contract replayed with --fresh",
               commands=[], sources=[], named_axioms={}, inline_reports={},
               started_unix=time.time())
    def save():
        (dest / "receipt.json").write_text(json.dumps(rec, indent=2) + "\n")
    def run(key, argv, cwd=project, timeout=240):
        cmd = [str(a) for a in argv]
        start = time.monotonic()
        try:
            p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=timeout)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            rc, out, err = 124, e.stdout or b"", e.stderr or b""
        item = dict(label=key, command=cmd, cwd=str(cwd), exit_code=rc,
                    seconds=round(time.monotonic() - start, 3))
        for side, raw in [("stdout", out), ("stderr", err)]:
            path = streams / (key + "." + side)
            path.write_bytes(raw)
            item[side] = path.relative_to(dest).as_posix()
            item[side + "_sha256"] = sha(raw)
        rec["commands"].append(item)
        print(key, rc, item["seconds"], flush=True)
        if rc or err:
            save()
            print(out.decode(errors="replace")[-24000:], flush=True)
            print(err.decode(errors="replace")[-24000:], flush=True)
        need(rc == 0 and not err, key + " did not complete cleanly")
        return out

    def compile_module(name, strict, timeout=240):
        src, obj = name + ".lean", name + ".olean"
        out = run("compile-" + name, [lean, *FLAGS, *(BINDERS if strict else []),
                  "-o", obj, src], timeout=timeout)
        msgs = [json.loads(l) for l in out.decode().splitlines() if l]
        need(all(m.get("severity") == "information" and
                 m.get("fileName") == src and m["pos"]["column"] == 0 for m in msgs),
             "unexpected compiler output for " + name)
        need((project / obj).is_file() and (project / obj).stat().st_size, "missing " + obj)
        return msgs
    try:
        commit = run("source-commit", ["git", "rev-parse", "HEAD"], root).decode().strip()
        need(commit == os.environ["GITHUB_SHA"], "checkout drift")
        rec["source_commit"] = commit
        rec["source_tree"] = run("source-tree", ["git", "rev-parse", "HEAD^{tree}"], root).decode().strip()
        pin = (root / PACKET / "request.json").read_bytes()
        harness = Path(__file__).read_bytes()
        for name, raw in (("request.json", pin), ("runner.py", harness)):
            need(blob(raw) == run("pin-" + name, ["git", "rev-parse", commit + ":" + PACKET + name],
                                  root).decode().strip(), name + " differs from checkout")
            (dest / name).write_bytes(raw)
        need(sha(pin) == REQUEST_SHA, "wrong request")
        rec.update(request_sha256=sha(pin), harness_sha256=sha(harness),
                   harness_git_blob=blob(harness), lean_binary_sha256=sha(lean.read_bytes()),
                   leanchecker_binary_sha256=sha(checker.read_bytes()), release_sha256=RELEASE)
        q = json.loads(pin)
        need(q["session"] == SESSION and q["source_checkpoint"] == CHECKPOINT and
             q["foundation_checkpoint"] == FROZEN and q["registered_problem_solved"] is False,
             "session or scope drift")
        need(q["indices"] == rec["indices"], "wrong case list")
        need(q["contract_sha256"] == sha(FIXED.encode()) and q["audit_names"] == NAMES,
             "fixed contract or reports drifted")
        need([s["module"] for s in q["sources"]] == MODULES, "source order differs")
        need(q["sources"][-2]["path"] == "lemmas/" + CORE + ".lean" and
             q["sources"][-2]["imports"] == ["CopyCore"] and
             q["sources"][-1]["path"] == "lemmas/" + TARGET + ".lean" and
             q["sources"][-1]["imports"] == [CORE], "wrong support proof closure")
        version = run("lean-version", [lean, "--version"]).decode().strip()
        need("version 4.33.1," in version and RUNTIME in version, "Lean version")
        rec["lean_version"] = version
        graph = {}
        # Freeze every source and its committed hash before starting expensive work.
        ls = run("source-index", ["git", "ls-tree", "-r", "--full-tree", "HEAD", "--",
                                  *[s["path"] for s in q["sources"]]], root)
        tracked = {l.split("\t", 1)[1]:l.split()[2] for l in ls.decode().splitlines()}
        for i, s in enumerate(q["sources"]):
            name, path = s["module"], s["path"]
            raw = (root / path).read_bytes()
            need(tracked[path] == s["git_blob"] == blob(raw) and sha(raw) == s["sha256"],
                 "source mismatch " + path)
            imports = screen(raw, name, s["imports"])
            need(all(k == "Init" or k in MODULES[:i] for k in imports), "unknown import")
            graph[name] = imports
            file = project / (name + ".lean")
            file.write_bytes(raw)
            rec["sources"].append(dict(s, bytes=len(raw), staged_path=file.name, state="staged"))
        reach = {TARGET}
        queue = [TARGET]
        while queue:
            for dep in graph[queue.pop()]:
                if dep != "Init" and dep not in reach:
                    reach.add(dep)
                    queue.append(dep)
        need(reach == set(MODULES), "disconnected source")
        rec["reachable_source_modules"] = sorted(reach)
        save()
        for s in rec["sources"]:
            name = s["module"]
            is_new = name in (CORE, TARGET)
            msgs = compile_module(name, is_new, 1800 if is_new else 300)
            expected = s["inline_reports"]
            need(len(msgs) == len(expected), "unexpected report count in " + name)
            lines = (project / s["staged_path"]).read_text().splitlines()
            for msg, decl in zip(sorted(msgs, key=lambda m:m["pos"]["line"]), expected):
                line = lines[msg["pos"]["line"]-1].strip()
                need(line.startswith("#print axioms ") and
                     line.split()[-1] in (decl, decl.split(".")[-1]), "inline location")
                need(decl not in rec["inline_reports"], "duplicate report")
                rec["inline_reports"][decl] = dict(axioms=parse_axioms(decl, msg["data"]),
                                                    report=msg["data"].strip())
            s.update(state="compiled", olean_sha256=sha((project / (name + ".olean")).read_bytes()))
            save()
            if not is_new:
                replay = run("replay-" + name, [checker, "-v", name], timeout=300)
                need(replay.decode().strip() == "replaying " + name, "wrong replay marker")
                s["ordinary_replay"] = "passed"
                save()
        need(len(rec["inline_reports"]) == 52, "wrong prerequisite report count")
        c = project / (CONTRACT + ".lean")
        c.write_text(FIXED)
        need(not compile_module(CONTRACT, True), "unexpected contract report")
        rec["contract"] = dict(module=CONTRACT, source_sha256=sha(c.read_bytes()),
                               olean_sha256=sha(c.with_suffix(".olean").read_bytes()),
                               statement="∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 50, 54, 60, 61, 62, 63, 75, 78, 80, 84, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 195, 196, 197, 198, 200, 204, 209, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 345, 346, 347, 348, 354, 444, 453, 465, 510, 513, 530, 534, 560, 563, 564, 570, 571, 572, 573, 576, 578, 585, 586, 587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 915, 916, 917, 918, 919, 920, 924, 963, 975] : List Nat), E107Copy91.Refuted i", state="compiled")
        lines = ["import " + CONTRACT, ""]
        for name in NAMES:
            lines.extend(["#check @_root_." + name, "#print axioms _root_." + name])
        (project / (AUDIT + ".lean")).write_text("\n".join(lines) + "\n")
        msgs = compile_module(AUDIT, True)
        by_line = {m["pos"]["line"]:m["data"] for m in msgs}
        need(len(by_line) == len(msgs) == 2 * len(NAMES), "audit count")
        target_types = []
        for i,name in enumerate(NAMES):
            ty, report = by_line[3+2*i], by_line[4+2*i].strip()
            ty_norm = " ".join(ty.lstrip("@").split())
            if name in NAMES[:2]:
                need(ty_norm.startswith(name + " : "), "wrong generic type report")
            else:
                need(ty_norm.startswith(name + " : ") and "E107Copy91.Refuted" in ty_norm,
                     "wrong type report for " + name)
                target_types.append(ty_norm[len(name + " : "):])
            rec["named_axioms"][name] = dict(type=ty, report=report, axioms=parse_axioms(name, report))
        need(len(target_types) == 2 and target_types[0] == target_types[1],
             "support type differs from independent contract")
        rec["audit_names"] = NAMES
        save()
        fresh = run("complete-fresh-kernel", [checker, "--fresh", "--verbose", CONTRACT], timeout=1800)
        need(fresh.decode().strip() == "replaying " + CONTRACT + " with --fresh", "wrong fresh marker")
        for s in rec["sources"]:
            path = project / s["staged_path"]
            need(sha(path.read_bytes()) == s["sha256"] and
                 sha(path.with_suffix(".olean").read_bytes()) == s["olean_sha256"], "post-replay drift")
            s["state"] = "accepted_in_fresh_contract_closure"
        need(sha(c.read_bytes()) == q["contract_sha256"] and
             sha(c.with_suffix(".olean").read_bytes()) == rec["contract"]["olean_sha256"], "contract changed")
        rec["compiled_objects"] = {f.name:sha(f.read_bytes()) for f in sorted(project.iterdir())
                                   if ".olean" in f.name or f.suffix in (".ilean", ".ir")}
        rec["contract"]["state"] = "accepted"
        rec["state"] = "accepted"
    except Exception as exc:
        rec["state"] = "failed"
        rec["failure"] = dict(type=type(exc).__name__, message=str(exc))
        (dest / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        rec["finished_unix"] = time.time()
        save()
        print("E107_SUPPORT_RECEIPT " + json.dumps(rec, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
