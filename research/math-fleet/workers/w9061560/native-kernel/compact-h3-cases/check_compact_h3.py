"""Check the seven original H3 color cases and their exact declared conclusion."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time


PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = "OMA.GreenP110Replay.compact_H3"
EXPECTED_SOURCE = "c83bb34355cf7b695322f14025677319ef513ff5c494c27a427d1f4d090fabfa"
EXPECTED_DECLARATION = "3ea9cb1a1172706e2d11f0805d0b79f33a183aaabf4061554d973a4b17c49c3e"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def split_prerequisite(text):
    """Separate the original source on complete namespace boundaries."""
    shared = "OMA.W315FirstRed.Window.Fast."
    markers = ["namespace " + shared + suffix + "\n" for suffix in
               ["Compressed", "HuffmanProfile12", "HuffmanProfile13", "HuffmanProfile14"]]
    markers.append("namespace OMA.GreenP110Replay\ntheorem bit_singleton")
    require(all(text.count(m) == 1 for m in markers), "Changed original namespace layout")
    offsets = [0] + [text.index(m) for m in markers] + [len(text)]
    require(offsets == sorted(set(offsets)), "Unexpected original declaration order")
    parts = [text[a:b] for a, b in zip(offsets, offsets[1:])]
    require("".join(parts) == text, "Lost source bytes during splitting")
    axiom = lambda decl: "\n#print axioms " + decl + "\n"
    def importing(module, body):
        return "prelude\nimport " + module + "\nset_option exponentiation.threshold 1024\n" + body
    files = {"GreenH3Core": parts[0],
             "GreenH3Decoder": importing("GreenH3Core", parts[1]) + axiom(shared + "Compressed.packet")}
    for profile, part in zip([12, 13, 14], parts[2:5]):
        name = "GreenH3Terminal" + str(profile)
        files[name] = importing("GreenH3Decoder", part) + axiom(shared + "HuffmanProfile" + str(profile) + ".closed")
    files["GreenTerminalProfiles"] = importing("GreenH3Terminal12\nimport GreenH3Terminal13\nimport GreenH3Terminal14", parts[5])
    return files


def main():
    here = Path(__file__).resolve().parent
    spatial = here.parent
    work, evidence = [Path(x).resolve() for x in sys.argv[1:]]
    work.mkdir()
    evidence.mkdir()
    plan = json.loads((here / "complete.json").read_bytes())
    require(subprocess.check_output(["lean", "--githash"], text=True).strip() == PIN, "Compiler commit")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.33.1," in version, "Compiler version")
    original = (spatial / "compact-terminal-profiles/GreenTerminalProfiles.lean").read_bytes()
    require(digest(original) == EXPECTED_SOURCE, "Original three-profile source")
    modules = split_prerequisite(original.decode("utf8"))
    for path, expected in plan["source_files"].items():
        data = (spatial / path).read_bytes()
        require(digest(data) == expected, "Checked source differs at " + path)
        name = Path(path).stem
        require(name not in modules and name.isidentifier() and len(data) <= 524288, "Module binding " + name)
        modules[name] = data.decode("utf8")
    require("GreenCompactH3" in modules, "Missing final H3 module")
    start, end = "def H3 : Prop :=", "\n\nend OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1"
    final = modules["GreenCompactH3"]
    require(final.count(start) == final.count(end) == 1, "Final H3 signature")
    decl = final[final.index(start):final.index(end)]
    partition = spatial.parent / "partition"
    family = "Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1"
    reduction = (partition / "reductions" / (family + ".lean")).read_bytes()
    proof = (partition / "proofs" / (family + ".H3.lean")).read_bytes()
    def git_id(data):
        return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(git_id(reduction) == "f38f52e2d00fa28e8c22e147411c0f9253682de4"
            and git_id(proof) == "3fad193facd5772089fb5b3c594311c0370a845c", "Original checker inputs")
    stock = reduction.decode("utf8")
    original_decl = stock[stock.index(start):stock.index("def H4 : Prop :=", stock.index(start))].rstrip()
    require(decl == original_decl and digest(decl.encode("utf8")) == EXPECTED_DECLARATION, "Exact H3 declaration")
    original_proof = proof.decode("utf8")
    for index, profile in enumerate([4, 6, 9, 11, 12, 13, 14]):
        red = re.search(r"^def red" + str(index) + r" : Nat := (0x[0-9a-f]+)$", original_proof, re.M)
        blue = re.search(r"^def blue" + str(index) + r" : Nat := (0x[0-9a-f]+)$", original_proof, re.M)
        require(red and blue, "Missing original seed " + str(index))
        statement = "theorem closed : OMA.W315FirstRed.ClosedState 218 (" + red[1] + "," + blue[1] + ") :="
        require(sum(source.count(statement) for source in modules.values()) == 1, "Original H3 seed binding " + str(profile))
    require(plan["original_trace_nodes"] == 4647000 and plan["trace_nodes_by_profile"] ==
            {"4":2614331,"6":725449,"9":821132,"11":208474,"12":56964,"13":163697,"14":56953}, "Full geometric scope")
    for name, source in modules.items():
        terms = re.sub(r'"[^"\n]*"', '""', source)
        require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:(?:public|private|protected)\s+)?(?:axiom|unsafe)\b", terms, re.M), "Disallowed proof syntax " + name)
    imports = {}
    for name, source in modules.items():
        (work / (name + ".lean")).write_text(source, encoding="utf8")
        imports[name] = {n for line in re.findall(r"^import ([^\n]+)$", source, re.M) for n in line.split()
                         if n not in {"Init", "Std", "Lean"} and not n.startswith(("Init.", "Std.", "Lean."))}
        require(imports[name] <= modules.keys(), "Missing imported module for " + name)
    required, todo = set(), ["GreenCompactH3"]
    while todo:
        name = todo.pop()
        if name not in required:
            required.add(name)
            todo.extend(imports[name])
    require(required == modules.keys(), "Unreachable declared module")
    env = dict(os.environ, LEAN_PATH=str(work))
    def check(name):
        cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        started = time.monotonic()
        result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=2400)
        (evidence / (name + ".stdout")).write_text(result.stdout)
        (evidence / (name + ".stderr")).write_text(result.stderr)
        report = dict(module=name, command=cmd, exit_status=result.returncode, wall_seconds=time.monotonic()-started,
                      source_sha256=digest((work / (name + ".lean")).read_bytes()))
        def save(): (evidence / (name + ".json")).write_text(json.dumps(report, indent=2) + "\n")
        save()
        require(result.returncode == 0 and not result.stderr.strip(), name + " " + result.stdout[-12000:] + result.stderr[-4000:])
        audit, cursor = {}, 0
        for match in re.finditer(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", result.stdout):
            require(not result.stdout[cursor:match.start()].strip(), name + " unexpected diagnostics")
            cs = [] if not match[2] else [s.strip() for s in match[2].split(",")]
            require(match[1] not in audit and set(cs) <= AXIOMS, name + " axiom overflow")
            audit[match[1]] = cs
            cursor = match.end()
        requested = re.findall(r"^#print axioms ([^\s]+)\s*$", modules[name], re.M)
        require(not result.stdout[cursor:].strip() and set(requested) == audit.keys(), name + " incomplete axiom report")
        obj = work / (name + ".olean")
        require(obj.stat().st_size > 0, "Missing kernel object " + name)
        report.update(axioms=audit, olean_sha256=digest(obj.read_bytes()))
        save()
        return report
    accepted, pending, running = {}, set(modules), {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        while pending or running:
            for name in sorted(pending):
                if len(running) == 2:
                    break
                if imports[name] <= accepted.keys():
                    pending.remove(name)
                    running[pool.submit(check, name)] = name
            require(running, "Cyclic module dependencies")
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                name = running.pop(future)
                accepted[name] = future.result()
                print(f"{len(accepted)}/{len(modules)} accepted: {name}", flush=True)
    require(ROOT in accepted["GreenCompactH3"]["axioms"], "Final theorem was not audited")
    summary = {"status":"PASSED", "compiler":version, "workflow_commit":os.environ["GITHUB_SHA"],
               "original_trace_nodes":plan["original_trace_nodes"], "modules":len(accepted),
               "exact_h3_sha256":EXPECTED_DECLARATION, "final":accepted["GreenCompactH3"]}
    (evidence / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
