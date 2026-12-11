#!/usr/bin/env python3
"""Offline authentication of the original conditional Mathlib prefix.

No Lean, workflow, network, or Git operation is performed. The
original setup archive is reassembled temporarily from its unchanged parts.
"""
from pathlib import Path
import hashlib
import io
import json
import math
import re
import runpy
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
RUN, JOB, HEAD = 48461993950, 148864378947, "1edfdc16fc47a782cfc9a80fdf60d2b6f88ff05e"
INPUT = "4baee40c9254acf3be2b2acad5fee36bd3fe203f"
NAMES = ["WitegRegisteredStart.initial_state", "WitegRegisteredBalance.from_registered",
         "WitegRegisteredLive.initial", "WitegNumericInstructions.finish", "WitegRejectedCover.registered_of_rows"]
ARTS = [(16361691869, "input", 147966, "8090c38ec226a9e6498805f12eccf048438e209a9da0efe51cb3cba08c797b0d"),
        (16360579911, "result", 4665657, "b08980410ef880bbeeab5a4d5929c66af1b2775a9156107182586bd88cb3f43f")]
PINS = {"original-workflow.yml": "c1459966e9a61053c6a9badb3e34681a6fdaf8c6",
        "original-driver.py": "c5246cd6a37fc8db737b72939e629df94e9710b7",
        "derive.py": "b22bc5bb5a92354f53ca2428b10fada16dc86535",
        "adapter-review.json": "c0702a54a5558e67ca5eb902ea465cbbe29e5e50",
        "inputs/Registered.lean": "9e292f19a977978d8dc4a9fc75222d7b44f4ad1a",
        "inputs/WitegRegisteredStart.lean": "a65cc05dbfa12512e6a66ff37c9c9033453b9730",
        "inputs/WitegRegisteredBalance.lean": "c6ac6554e2e0fe73520998f54e6bd7bde7a14ed9",
        "setup-audit.py": "87ebba9541502fd32db524345827d17f5f470071",
        "setup/receipt.json": "d5d2fe0365a6accae0ddd0306b509ef5e1cc0cb8",
        "setup/parts.json": "175e37fa1cb78922b957e6f20d6bead6adf2576d",
        "setup/metadata.json": "0aec192f1194e9d1cfa3f73259b086164586ede9",
        "setup/reassemble.py": "71ecfd91ce7ccaa7497ba5a169c7df9e08f7f2e5"}


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read_json(path):
    return json.loads((ROOT / path).read_bytes())


def reconstruct():
    report = read_json("adapter-review.json")
    original = (ROOT / "inputs/Registered.lean").read_bytes()
    need(blob(original) == report["base"]["blob"] and sha(original) == report["base"]["sha256"], "base source")
    text = original.decode()
    for row, name in zip(report["repairs"], ["WitegRegisteredStart.lean", "WitegRegisteredBalance.lean"], strict=True):
        raw = (ROOT / "inputs" / name).read_bytes()
        need(blob(raw) == row["repair_blob"], "adapter source " + name)
        marker = "theorem " + row["name"].split(".")[-1] + " "
        source = raw.decode()
        need(source.count(marker) == 1, "adapter theorem boundary")
        old = "\n".join(original.decode().split("\n")[row["old_first"] - 1:row["old_last"]])
        new = "\n".join(l for l in source[source.index(marker):].split("#print axioms")[0].split("\n") if l.strip())
        need(old == row["old"] and new == row["replacement"] and text.count(old) == 1 and
             old.split(":= by", 1)[0] == new.split(":= by", 1)[0], "adapter signature or body binding")
        text = text.replace(old, new, 1)
    inverse = text
    for row in reversed(report["repairs"]):
        need(inverse.count(row["replacement"]) == 1, "inverse uniqueness")
        inverse = inverse.replace(row["replacement"], row["old"], 1)
    need(inverse.encode() == original, "unrelated original source changed")
    intermediate = text.encode()
    need(report["temporary_byte_binding"] == {"bytes": len(intermediate), "git_blob": blob(intermediate), "sha256": sha(intermediate)} and
         sha(intermediate) == "5a0756e999e364534980e1d66aa747ef00af51e20a9c833b3d95a3c5b66e9289", "intermediate derivative")
    edits = [("  · rw [zero,Rat.mkRat_zero]; exact Rat.le_refl", "  · rw [zero,Rat.mkRat_zero]"),
             ("  have dist : actual.Nodup := slab_fresh.map (fun p => (p,cost p))\n    (fun _ _ ne he => ne (congrArg Prod.fst he))",
              "  have inject : Function.Injective (fun p : Nat => (p,cost p)) := by\n    intro a b h\n    exact congrArg Prod.fst h\n  have dist : actual.Nodup := slab_fresh.map inject")]
    for before, after in edits:
        need(text.count(before) == 1, "integrated repair uniqueness")
        text = text.replace(before, after, 1)
    lines, count = text.splitlines(keepends=True), 0
    for i in range(4402, len(lines)):
        lines[i], n = re.subn(r"([≤<])(?=[ims])", r"\1 ", lines[i])
        count += n
    need(count == 25, "comparison-token repair count")
    full = "".join(lines).encode()
    need(sha(full) == "2341eac2bff3d81eec8fec4cf2a36c0db10587ab0d8f7150f56b510bb6ff9ea8", "revised full source")
    boundary = b"\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\ntheorem OMA.solution : "
    need(full.count(boundary) == 1, "final proof boundary")
    beginning = full.split(boundary)[0]
    omitted = full[len(beginning):]
    prefix = beginning + b"\n" + b"".join(("#print axioms " + name + "\n").encode() for name in NAMES)
    need(sha(prefix) == "119cbb488a5b96036990c672f413a67c45573a058fbda9e5c357f11b5f1edd14" and
         b"theorem OMA.solution" not in prefix and b"decide +kernel" in omitted, "conditional prefix boundary")
    return original, intermediate, full, prefix, omitted


def authenticate_setup():
    rows = read_json("setup/parts.json")
    need([r["index"] for r in rows] == list(range(17)), "setup part order")
    parts = []
    for row in rows:
        raw = (ROOT / "setup" / Path(row["path"]).name).read_bytes()
        need(len(raw) == row["size"] and sha(raw) == row["sha256"] and blob(raw) == row["blob"], "setup part bytes")
        parts.append(raw)
    raw = b"".join(parts)
    need(len(raw) == 16890377 and sha(raw) == "7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0", "reassembled setup ZIP")
    reader = runpy.run_path(str(ROOT / "setup-audit.py"))
    with tempfile.TemporaryDirectory(prefix="audit-", dir=ROOT) as tmp:
        archive = Path(tmp) / "original-setup.zip"
        archive.write_bytes(raw)
        previous = tempfile.tempdir
        try:
            tempfile.tempdir = tmp
            result = reader["audit"](archive, read_json("setup/metadata.json"))
        finally:
            tempfile.tempdir = previous
    need(result == read_json("setup/receipt.json"), "original native-setup audit differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        need(z.testzip() is None, "setup ZIP CRC")
        manifest = json.loads(z.read("setup-manifest.json"))
    return result, manifest


def verify():
    for path, expected in PINS.items():
        need(blob((ROOT / path).read_bytes()) == expected, "pinned original Git blob " + path)
    run, job, listing = [read_json(n + ".json") for n in ["run", "job", "artifacts"]]
    for obj, identity in [(run, RUN), (job, JOB)]:
        need(obj["id"] == identity and obj["run_attempt"] == 1 and obj["head_sha"] == HEAD and
             obj["head_branch"] == "swarm/problem-Erdos1052.erdos_1052" and obj["status"] == "completed" and
             obj["conclusion"] == "success", "run/job identity or conclusion")
    need(run["workflow_id"] == 447832735 and run["event"] == "push" and
         run["path"] == ".github/workflows/erdos1052-h3-e6b4-bridge.yml" and
         run["repository"]["full_name"] == run["head_repository"]["full_name"] == "tharunekam/math-work", "workflow binding")
    need(job["run_id"] == RUN and job["name"] == "prefix" and
         all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]), "job steps")
    metadata = {a["id"]: a for a in listing["artifacts"]}
    need(len(metadata) == listing["total_count"] == 2, "artifact inventory")
    packets, hashes = {}, {}
    expected_result = {"H3Bridge.lean", "Revised.txt", "H3Bridge.olean", "cache.log", "commands.json",
                       "compile.resources", "compile.stderr", "compile.stdout", "kernel.resources", "kernel.stderr",
                       "kernel.stdout", "lean-version.txt", "native-imports.sha256", "no-build.log", "omitted-final-proof.txt",
                       "prefix.json", "setup-authentication.json", "warm.log"}
    for identity, scope, size, digest in ARTS:
        name = f"h3-prefix-{scope}-{RUN}-1"
        obj = metadata[identity]
        binding = obj["workflow_run"]
        need(obj["name"] == name and obj["size_in_bytes"] == size and obj["digest"] == "sha256:" + digest and
             binding["id"] == RUN and binding["head_sha"] == HEAD and
             binding["repository_id"] == binding["head_repository_id"] == 1481102258, "artifact binding")
        raw = (ROOT / (name + ".zip")).read_bytes()
        need(len(raw) == size and sha(raw) == digest, "original artifact bytes")
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            infos = z.infolist()
            expected = expected_result if scope == "result" else {"H3Bridge.lean", "setup-authentication.json", "omitted-final-proof.txt"}
            need(len(infos) == len(expected) and {i.orig_filename for i in infos} == expected and
                 all(i.filename == i.orig_filename and not i.is_dir() and not i.flag_bits & 1 for i in infos), "ZIP inventory")
            need(z.testzip() is None, "ZIP CRC")
            packet = {i.filename: z.read(i) for i in infos}
        packets[scope] = packet
        for name, data in packet.items():
            hashes[scope + "/" + name] = {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}
    inp, out = packets["input"], packets["result"]
    need(all(out[n] == b for n, b in inp.items()), "source/setup changed between input and result")
    original, intermediate, full, prefix, omitted = reconstruct()
    need(full == out["Revised.txt"] and prefix == out["H3Bridge.lean"] and omitted == out["omitted-final-proof.txt"], "independent source derivation")
    setup, manifest = authenticate_setup()
    need(setup == json.loads(out["setup-authentication.json"]), "hosted native-setup authentication")
    receipt, commands = json.loads(out["prefix.json"]), json.loads(out["commands.json"])
    need(commands == receipt["commands"] and len(commands) == 2, "command receipt binding")
    expected_commands = [["lean", "-j1", "--json", "-o", "H3Bridge.olean", "H3Bridge.lean"], ["leanchecker", "-v", "H3Bridge"]]
    for cmd, name, argv in zip(commands, ["compile", "kernel"], expected_commands, strict=True):
        need(cmd["name"] == name and cmd["cmd"] == argv and cmd["exit"] == 0 and
             math.isfinite(cmd["seconds"]) and cmd["seconds"] >= 0, "actual command result")
        for suffix in ["stdout", "stderr", "resources"]:
            need(cmd[suffix] == sha(out[name + "." + suffix]), "raw command stream digest")
        need(out[name + ".stderr"] == b"" and b"Exit status: 0" in out[name + ".resources"], "command raw status")
    need(out["kernel.stdout"] == b"replaying H3Bridge\n", "kernel replay marker")
    need(sha(out["H3Bridge.olean"]) == receipt["olean_sha256"] ==
         "cc313ccf028ae6ad70d39af49b3ec1fff258cbd8b67bc0243d5ce222ff64f6e9", "actual object byte digest")
    messages = [json.loads(l) for l in out["compile.stdout"].decode().splitlines() if l.strip()]
    warnings = [m for m in messages if m["severity"] == "warning"]
    need(len(messages) == 18 and len(warnings) == 13 and not any(m["severity"] == "error" for m in messages), "compiler diagnostics")
    audits = []
    for name in NAMES:
        matches = [" ".join(m["data"].split()) for m in messages if m["severity"] == "information" and m["data"].startswith("'" + name + "' ")]
        need(matches == ["'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"], "named axiom result")
        audits.extend(matches)
    need(receipt["axioms"] == audits and receipt["warnings"] == 13 and receipt["stock_verdict"] is None and
         receipt["exact_boolean_verifiers_evaluated"] is False and receipt["diagnostic"] == "prefix only; not a solution" and
         receipt["proof_prefix_sha256"] == sha(prefix), "conditional receipt semantics")
    need(b"All targets up-to-date (8996 jobs)." in out["no-build.log"] and
         b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in out["lean-version.txt"], "full import closure/Lean pin")
    imports = {}
    for line in out["native-imports.sha256"].decode().splitlines():
        digest, path = line.split(None, 1)
        need(path not in imports and re.fullmatch("[0-9a-f]{64}", digest), "native import hash record")
        imports[path] = digest
    need(len(imports) == 10, "nine canonical ancestors plus FormalConjectures problem")
    comparisons = {p: manifest["payload_files"]["formal/" + p]["sha256"] == h
                   for p, h in imports.items() if "OMAReductions/" in p}
    need(len(comparisons) == 9 and all(comparisons.values()), "canonical ancestor object identities")
    peak = lambda name: int(re.search(rb"Maximum resident set size \(kbytes\): (\d+)", out[name + ".resources"])[1])
    result = {"accepted_component": True, "status": "AUTHENTICATED_CONDITIONAL_MATHLIB_PREFIX",
              "run_id": RUN, "job_id": JOB, "harness_commit": HEAD, "input_commit": INPUT,
              "input_members": 3, "result_members": 18, "all_member_hashes_verified": True,
              "source_derivation_reproduced": True, "adapter_signatures_unchanged": True,
              "base_source_sha256": sha(original), "adapter_derivative_sha256": sha(intermediate),
              "revised_full_source_sha256": sha(full), "checked_prefix_sha256": sha(prefix),
              "checked_prefix_git_blob": blob(prefix), "checked_prefix_bytes": len(prefix),
              "actual_olean_sha256": sha(out["H3Bridge.olean"]), "actual_olean_bytes": len(out["H3Bridge.olean"]),
              "compiler_exit": 0, "kernel_exit": 0, "compiler_seconds": commands[0]["seconds"], "kernel_seconds": commands[1]["seconds"],
              "compiler_peak_rss_kib": peak("compile"), "kernel_peak_rss_kib": peak("kernel"),
              "warning_count": 13, "error_count": 0, "named_axioms": audits,
              "original_setup_reauthenticated": setup, "canonical_object_hashes_match_original_setup": comparisons,
              "omitted_final_proof": omitted.decode(), "exact_boolean_verifiers_evaluated": False, "stock_verdict": None,
              "remaining": "The two final Boolean verifications and OMA.solution remain unevaluated; registered H3, uniform bounds and root stay OPEN.",
              "limitations": ["Compilation did not use warningAsError or an explicit Elab.async=false option; preserve all 13 warnings.",
                              "This audit runs no Lean. It authenticates the original separate compiler/kernel commands and actual archived object.",
                              "Only the nine original canonical native objects are present in the setup archive. The warmed FormalConjectures problem object's hash is a hosted report."]}
    raw_dir = ROOT / "raw-result"
    raw_dir.mkdir(exist_ok=True)
    for name, data in out.items():
        if name != "H3Bridge.olean":
            (raw_dir / name).write_bytes(data)
    for name, data in [("authentication.json", result), ("all-member-hashes.json", hashes), ("warnings.json", warnings)]:
        (ROOT / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    verify()
