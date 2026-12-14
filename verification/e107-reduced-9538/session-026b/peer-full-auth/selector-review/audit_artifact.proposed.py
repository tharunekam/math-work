#!/usr/bin/env python3
"""Authenticate the one bound E107 root-group run; never execute Lean or a proof job."""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
import gzip
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys
import tempfile
import time
import zipfile

REPOSITORY = "tharunekam/math-work"
SESSION = "sess-20261214-0557-1754"
FREEZE = "01717ce337f7e9ac5db11173fc95dcec533c7d10"
HEAD = "6e3d55980085991e7a32fd478e690f8e9ffee5ed"
RUN, ATTEMPT, JOB, WORKFLOW = 49248379289, 1, 151511960620, 453208432
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
WORKFLOW_PATH = ".github/workflows/e107-root-group-integration-1754.yml"
ARTIFACT_NAME = f"e107-root-group-full-1754-{RUN}-{ATTEMPT}"
ARTIFACT_ID, ARTIFACT_BYTES = 16732672604, 559709559
ARTIFACT_SHA256 = "6883ad2d0b7a3cc61f8dfd761fd98829ddcce4e833e601578514c2fb78b43b0d"
DRIVER_PATH = "verification/e107-reduced-9538/session-1754/root-group-gate"
GROUPS = (0, 163, 256, 366, 376, 434, 512, 657, 716, 768, 883)
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "--json"]
ACTIVE_REQUEST = {"bytes": 240260,
    "sha256": "759833445918db3f3a4ada0d5a49f878bc275e0263ffb59eb9a55ead454c2856",
    "git_blob": "74df79af1aba7645bad288c317f7b774687c0c3a"}
SOURCE_SHA256 = {
    "request.json": "043e701d92ac6a581a490a109c9cd52ee80713ac6fa9e46dbdecf2acf7745b7b",
    "root-group-check.py": "25893fffc8c9320d8e087dba1a4b4a36195d8db570540137b0c44c1022a14c43",
    "bootstrap-runtime.py": "79a99a96210a417ca1bc1d29d4265a260be8a82a5c34a02a9f34e777464374c6",
    "emit-text-evidence.py": "9461462aa115c802a2df70b3d803a63e7846841d94c8ee6f2bfcfff8159db581",
    "workflow.yml": "d8d5bc1384c5204f45c7663bd9ce818412223b9309ca4875f3281e52702ae69b",
    "inputs/source-graph.json": "273de9a92126654e53fd951f903850556ff82a5064974b7c02e983a3409fdb05",
    "inputs/source-inventory.json": "3696e450b359b0bf82ce591caac26685e1905e822249c76933e011fbf887feed",
}
ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
BASE_TARGET = "+FormalConjectures.ErdosProblems.«107»"
MiB = 1024 * 1024
CHECKS = []


def need(value, label):
    CHECKS.append({"check": label, "passed": bool(value)})
    if not value:
        raise ValueError(label)


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fields(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}


def pin(data, expected, label):
    need(fp(data) == fields(expected), "Exact bytes: " + label)


def safe_name(name):
    p = PurePosixPath(name)
    need(bool(name) and not p.is_absolute() and ".." not in p.parts
         and "\0" not in name and "\\" not in name, "Safe archive path: " + name)
    return p


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def stream_fp(stream, size, destination=None):
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count, first = 0, b""
    for block in iter(lambda: stream.read(MiB), b""):
        count += len(block)
        need(count <= size, "Stream does not exceed declared member size")
        sha.update(block)
        git.update(block)
        if len(first) < 5:
            first += block[:5 - len(first)]
        if destination is not None:
            destination.write(block)
    need(count == size, "Complete streamed member size")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}, first


class ZipEvidence:
    """Inspect all bytes and CRCs; never extract archived paths or binary trees."""
    def __init__(self, source, label, retained):
        self.zip = zipfile.ZipFile(source)
        self.label, self.retained = label, retained
        self.infos = self.zip.infolist()
        names = [i.filename for i in self.infos]
        need(0 < len(names) < 20000 and len(names) == len(set(names)), label + ": unique finite inventory")
        need(sum(i.file_size for i in self.infos) < 6 * 1024**3, label + ": bounded inflated inventory")
        self.entries, self.identities, self.headers = {}, {}, {}
        for info in self.infos:
            safe_name(info.filename)
            need(info.orig_filename == info.filename, label + ": no truncated ZIP name")
            need(not stat.S_ISLNK(info.external_attr >> 16), label + ": no symlink member")
            need(not (info.flag_bits & 1), label + ": no encrypted member")
            need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 label + ": supported compression")
            need(info.file_size <= 256 * MiB, label + ": bounded individual member")
            self.entries[info.filename] = info

    def fingerprint(self, name):
        if name not in self.identities:
            info = self.entries[name]
            with self.zip.open(info) as stream:
                self.identities[name], self.headers[name] = stream_fp(stream, info.file_size)
        return self.identities[name]

    def read(self, name, limit=32 * MiB):
        info = self.entries[name]
        need(not info.is_dir() and info.file_size <= limit, self.label + ": bounded text " + name)
        data = self.zip.read(info)  # Reading to EOF also checks CRC.
        actual = fp(data)
        need(actual["bytes"] == info.file_size, self.label + ": text size " + name)
        if name in self.identities:
            need(actual == self.identities[name], self.label + ": stable reread " + name)
        self.identities[name], self.headers[name] = actual, data[:5]
        return data

    def json(self, name):
        return json.loads(self.read(name))

    def spool(self, name):
        info = self.entries[name]
        need(shutil.disk_usage(self.retained).free > info.file_size + 8 * MiB,
             self.label + ": bounded room for one nested ZIP")
        handle = tempfile.TemporaryFile(dir=self.retained)
        try:
            with self.zip.open(info) as stream:
                actual, first = stream_fp(stream, info.file_size, handle)
            if name in self.identities:
                need(actual == self.identities[name], self.label + ": nested ZIP stable")
            self.identities[name], self.headers[name] = actual, first
            handle.seek(0)
            return handle
        except Exception:
            handle.close()
            raise

    def complete_inventory(self, destination):
        rows = []
        for info in self.infos:
            identity = self.fingerprint(info.filename)
            rows.append(dict(path=info.filename, directory=info.is_dir(),
                crc32=f"{info.CRC:08x}", compressed_bytes=info.compress_size,
                compression_method=info.compress_type, **identity))
        data = (json.dumps(rows, sort_keys=True, separators=(",", ":")) + "\n").encode()
        packed = gzip.compress(data, mtime=0)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(packed)
        return {"members": len(rows), "uncompressed_inventory": fp(data),
                "compressed_inventory": fp(packed), "file": str(destination)}

    def retain_text(self, prefix, destination, inner=False):
        suffixes = {".json", ".lean", ".py", ".yml", ".yaml", ".md", ".txt",
                    ".tsv", ".stdout", ".stderr"}
        count = 0
        for name, info in self.entries.items():
            if info.is_dir() or not name.startswith(prefix):
                continue
            rel = name[len(prefix):]
            wanted = PurePosixPath(rel).suffix in suffixes
            if inner:
                wanted = rel in ("summary.json", "runtime.json", "SHA256SUMS") or rel.startswith(
                    ("raw/", "stock/", "provenance/", "setup/"))
            if not wanted:
                continue
            data = self.read(name)
            data.decode("utf-8")
            path = destination.joinpath(*safe_name(rel).parts)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            count += 1
        return count

    def close(self):
        self.zip.close()


def family(archive, base, expected, label):
    primary = base + ".olean"
    stem = PurePosixPath(base).name
    directory = str(PurePosixPath(base).parent)
    allowed = {stem + s for s in (".olean", ".olean.server", ".olean.private")}
    allowed |= {x + ".hash" for x in list(allowed)}
    need(stem + ".olean" in expected and set(expected) <= allowed, label + ": legal full object family")
    need(all(n[:-5] in expected for n in expected if n.endswith(".hash")), label + ": no orphan hash")
    actual_names = {n for n in archive.entries
                    if str(PurePosixPath(n).parent) == directory
                    and PurePosixPath(n).name.startswith(stem + ".olean")}
    need(actual_names == {str(PurePosixPath(directory) / n) for n in expected},
         label + ": exact object member inventory")
    need(not any(base + s in archive.entries for s in (".ir", ".ir.sig", ".ir.hash", ".ir.sig.hash")),
         label + ": no adjacent IR")
    for filename, identity in expected.items():
        name = str(PurePosixPath(directory) / filename)
        need(archive.fingerprint(name) == identity, label + ": object bytes " + filename)
    need(archive.headers[primary] == b"olean", label + ": genuine primary object header")


def literal_audit(request):
    q, assembly = request["quadrants"], request["assembly"]
    names = [ROOT + ".main"] + [x["theorem"] for x in q] + [assembly["theorem"]]
    examples = [(" → ".join([x["target"] for x in q] + [TARGET]), ROOT + ".main")]
    examples += [(x["target"], x["theorem"]) for x in q] + [(TARGET, assembly["theorem"])]
    lines = ["import " + assembly["module"], "",
             "/-! Exact registered H2 contracts; sess-20261214-0557-1754. -/", ""]
    lines += ["example : " + typ + " := " + term for typ, term in examples] + [""]
    for name in names:
        lines += ["#check " + name, "#print axioms " + name]
    return names, ("\n".join(lines) + "\n").encode()


def check_api(run, jobs, artifact, expected, label, job_name=None):
    need(run["id"] == expected["run_id"] and run["run_attempt"] == expected["attempt"]
         and run["head_sha"] == expected["head_sha"] and run["workflow_id"] == expected["workflow_id"]
         and run["status"] == "completed" and run["conclusion"] == "success",
         label + ": successful exact original run/attempt/head/workflow")
    matches = [j for j in jobs["jobs"] if j["id"] == expected["job_id"]]
    need(len(matches) == 1, label + ": unique bound job")
    job = matches[0]
    need(job["run_id"] == expected["run_id"] and job["run_attempt"] == expected["attempt"]
         and job["head_sha"] == expected["head_sha"] and job["status"] == "completed"
         and job["conclusion"] == "success", label + ": successful exact job")
    if job_name is not None:
        need(job["name"] == job_name, label + ": exact job name")
    need(artifact["id"] == expected["artifact_id"] and artifact["name"] == expected["name"]
         and artifact["size_in_bytes"] == expected["bytes"] and artifact["expired"] is False
         and artifact["digest"] == "sha256:" + expected["sha256"]
         and artifact["workflow_run"]["id"] == expected["run_id"]
         and artifact["workflow_run"]["head_sha"] == expected["head_sha"],
         label + ": exact original artifact API identity")
    return job


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    for name in ("metadata", "sources", "report", "text_output"):
        parser.add_argument("--" + name.replace("_", "-"), type=Path, required=True)
    args = parser.parse_args()
    report = {"schema": "e107-root-group-independent-artifact-audit-v1", "session": SESSION,
              "complete": False, "registered_H2_native_proved": False,
              "new_lean_execution": False, "reused_imports_freshly_kernel_replayed": False,
              "runtime_object_forest_independently_replayed": False,
              "upstream_official_checked": False, "publication_performed": False,
              "original_preparation_commit": FREEZE, "executed_controls_commit": HEAD,
              "closure_source_commit": "02debd1b82682de8c110cbc7f93986bebf99f1ac",
              "run_id": RUN, "attempt": ATTEMPT,
              "job_id": JOB, "workflow_id": WORKFLOW, "head_sha": HEAD,
              "observed_utc": datetime.now(timezone.utc).isoformat(), "failure": None,
              "reader": fp(Path(__file__).read_bytes()), "argv": sys.argv,
              "python": sys.version, "groups": []}
    outer = None
    started = time.monotonic()
    try:
        need(not args.text_output.exists(), "Text output must be a new directory")
        args.text_output.mkdir(parents=True)
        source_data = {}
        for name, digest in SOURCE_SHA256.items():
            data = (args.sources / name).read_bytes()
            need(hashlib.sha256(data).hexdigest() == digest, "Immutable external source: " + name)
            source_data[name] = data
        frozen = json.loads(source_data["request.json"])
        need(frozen["enabled"] is False and frozen["target"] == TARGET
             and [p["group"] for p in frozen["groups"]] == list(GROUPS), "Exact frozen disabled request")
        graph = json.loads(source_data["inputs/source-graph.json"])
        graph_rows = {row["module"]: row for row in graph["modules"]}
        new_specs = [dict(q["source"], module=q["module"], source_path=q["source"]["path"])
                     for q in frozen["quadrants"]] + [frozen["assembly"], frozen["audit"]]
        new_names = [x["module"] for x in new_specs]
        closure_sources = {}
        for spec in new_specs:
            data = (args.sources / "closure-sources" / (spec["module"] + ".lean")).read_bytes()
            pin(data, spec, "Independent immutable closure source: " + spec["module"])
            closure_sources[spec["module"]] = data
        need(len(graph_rows) == 75 and len(set(new_names)) == 6, "Exact 75/69/6 source graph")
        expected_reused = set(graph_rows) - set(new_names)
        for provider in frozen["groups"]:
            rel = provider["acceptance_report"]["path"].removeprefix(DRIVER_PATH + "/")
            data = (args.sources / rel).read_bytes()
            pin(data, provider["acceptance_report"], "external original reader report")
            source_data[rel] = data
        meta_data = {n: (args.metadata / n).read_bytes()
                     for n in ("run.json", "jobs.json", "artifact.json")}
        for name, data in meta_data.items():
            path = args.text_output / "metadata" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        for name, data in source_data.items():
            path = args.text_output / "external-sources" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        for module, data in closure_sources.items():
            path = args.text_output / "external-closure-sources" / (module + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        run, jobs, artifact = [json.loads(meta_data[n]) for n in ("run.json", "jobs.json", "artifact.json")]
        digest = artifact["digest"]
        need(re.fullmatch(r"sha256:[0-9a-f]{64}", digest), "Actual original artifact digest is present")
        expected = {"run_id": RUN, "attempt": ATTEMPT, "head_sha": HEAD, "job_id": JOB,
                    "workflow_id": WORKFLOW, "artifact_id": ARTIFACT_ID, "name": ARTIFACT_NAME,
                    "bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256}
        job = check_api(run, jobs, artifact, expected, "root", "registered-h2")
        need(run["repository"]["full_name"] == REPOSITORY and run["head_branch"] == BRANCH
             and run["path"] == WORKFLOW_PATH, "Exact root repository, branch and workflow path")
        for step_name in ("Execute the pinned official runtime bootstrap",
                          "Authenticate the original closure then compile and replay all six new modules"):
            steps = [s for s in job["steps"] if s["name"] == step_name]
            need(len(steps) == 1 and steps[0]["conclusion"] == "success", "Actual successful step: " + step_name)
        need(args.archive.stat().st_size == expected["bytes"], "Original full ZIP size")
        with args.archive.open("rb") as stream:
            archive_identity, _ = stream_fp(stream, expected["bytes"])
        need(archive_identity["sha256"] == expected["sha256"], "Original full ZIP SHA256")
        report.update(artifact_id=artifact["id"], artifact=archive_identity,
                      metadata={k: fp(v) for k, v in meta_data.items()})
        outer = ZipEvidence(args.archive, "root", args.text_output)
        active_anchors = ("native-result/result.json", "context/run.json", "file-index.json")
        need(all(name in outer.entries and not outer.entries[name].is_dir()
                 for name in active_anchors), "Exact active top-level result/context/index members")
        prefix = ""
        report["result_zip_prefix"] = prefix
        def read(rel):
            return outer.read(prefix + rel)
        def js(rel):
            return json.loads(read(rel))
        result_bytes = read("native-result/result.json")
        result = json.loads(result_bytes)
        report["actual_result"] = fp(result_bytes)
        need(result["schema"] == "e107-root-group-reuse-receipt-v1"
             and result["complete"] is True and result["status"] == "NATIVE_REGISTERED_H2_ACCEPTED"
             and result["registered_H2_native_proved"] is True and result["failure"] is None,
             "Actual complete native registered H2 verdict")
        for key in ("reused_imports_freshly_kernel_replayed", "upstream_official_checked", "publication_performed"):
            need(result[key] is False, "Honest result boundary: " + key)
        need(result["rebuild_required"] == [] and result["discarded_incompatible_families"] == []
             and result["metadata_only_family_differences"] == [], "Exact fixed coherent original families")
        active_bytes = read("reviewed-controls/request.json")
        pin(active_bytes, ACTIVE_REQUEST, "actual activated request")
        active = json.loads(active_bytes)
        disabled = deepcopy(active)
        need(disabled["enabled"] is True, "Actually enabled request")
        disabled["enabled"] = False
        need(disabled == frozen, "Activation changes only the enabled Boolean")
        for name, data in source_data.items():
            if name != "request.json":
                need(read("reviewed-controls/" + name) == data, "Executed immutable control/input: " + name)
        need(read("context/executed-workflow.yml") == source_data["workflow.yml"],
             "Actual workflow is the reviewed source")
        own_run = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN),
                   "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_SHA": HEAD}
        context = js("context/run.json")
        need(all(context[k] == v for k, v in own_run.items())
             and context["GITHUB_WORKFLOW_SHA"] == HEAD
             and context["GITHUB_WORKFLOW_REF"] == REPOSITORY + "/" + WORKFLOW_PATH + "@refs/heads/" + BRANCH,
             "Actual execution workflow identity")
        need(result["github"] == own_run, "Root receipt actual run identity")
        need(read("native-result/provenance/reviewed-request.json") == active_bytes
             and read("native-result/provenance/root-group-check.py") == source_data["root-group-check.py"]
             and read("native-result/provenance/source-graph.json") == source_data["inputs/source-graph.json"],
             "Exact gate provenance sources")
        setup_bytes = read("runtime-setup/receipt.json")
        setup = json.loads(setup_bytes)
        need(setup["schema"] == "e107-runtime-bootstrap-receipt-v1"
             and all(setup[k] is True for k in ("complete", "executed",
                 "official_archive_digest_verified", "original_formal_module_built"))
             and setup["failure"] is None and setup["github"] == own_run
             and setup["reviewed_request"] == ACTIVE_REQUEST
             and setup["independently_authenticated"] is False
             and setup["runtime_object_forest_independently_replayed"] is False,
             "Actual successful same-run bootstrap receipt")
        runtime = active["runtime"]
        need(setup["runtime"] == runtime
             and setup["recipe"] == fp(source_data["bootstrap-runtime.py"])
             and setup["lean_archive_sha256"] == setup["archive"]["sha256"] == runtime["lean_archive_sha256"]
             and setup["base_build_target"] == BASE_TARGET
             and setup["base_module"] == BASE_TARGET[1:], "Exact runtime recipe and official archive pins")
        need(read("native-result/provenance/runtime-setup/receipt.json") == setup_bytes
             and read("native-result/provenance/runtime-setup/bootstrap") == source_data["bootstrap-runtime.py"],
             "Gate retains exact actual setup recipe and receipt")
        derived = deepcopy(active)
        derived["runtime_setup"]["report"] = dict(path="_run/runtime-setup/receipt.json", **fp(setup_bytes))
        derived_bytes = (json.dumps(derived, indent=2, sort_keys=True) + "\n").encode()
        need(read("native-result/provenance/request.json") == derived_bytes, "Exact one-field derived request")
        derivation = {"schema": "e107-one-field-runtime-derivation-v1",
                      "reviewed_request": ACTIVE_REQUEST, "derived_request": fp(derived_bytes),
                      "changed_json_paths": [["runtime_setup", "report"]], "before": None,
                      "after": derived["runtime_setup"]["report"],
                      "proof_source_artifact_and_recipe_fields_unchanged": True}
        need(js("native-result/provenance/derivation.json") == derivation
             and result["request_derivation"] == derivation, "Honest exact request derivation")
        need(result["controls"] == {"request": fp(derived_bytes), "reviewed_request": ACTIVE_REQUEST,
             "verifier": fp(source_data["root-group-check.py"])}, "Gate control identities")
        need(result["runtime"] == runtime, "Gate runtime pins")
        need(result["source_graph"] == dict(active["source_graph"], modules=75, new_modules=6, reused_modules=69)
             and result["source_inventory"] == dict(active["source_inventory"],
                 role="PLANNING_METADATA_ONLY", cross_mapped_to_native_exports=False), "Exact graph metadata")
        chosen, all_sources = {}, {}
        for provider in active["groups"]:
            g, a = provider["group"], provider["artifact"]
            base = "originals/group" + str(g) + "/"
            check_api(js(base + "run.json"), js(base + "jobs.json"), js(base + "artifact.json"),
                      a, "original group " + str(g))
            member_name = prefix + base + "artifact.zip"
            nested_handle = outer.spool(member_name)
            inner = None
            try:
                need(outer.identities[member_name]["bytes"] == a["bytes"]
                     and outer.identities[member_name]["sha256"] == a["sha256"], "Complete nested original ZIP")
                inner = ZipEvidence(nested_handle, "group" + str(g), args.text_output)
                receipt = provider["receipt"]
                summary_bytes = inner.read(receipt["member"])
                pin(summary_bytes, receipt, "original group summary")
                summary = json.loads(summary_bytes)
                report_rel = provider["acceptance_report"]["path"].removeprefix(DRIVER_PATH + "/")
                accepted = json.loads(source_data[report_rel])
                need(accepted["complete"] is True and accepted[f"group{g}_closed"] is True
                     and accepted["artifact_sha256"] == a["sha256"]
                     and accepted["summary_sha256"] == receipt["sha256"], "Original independent acceptance binding")
                need(summary["complete"] is True and summary[f"group{g}_closed"] is True
                     and summary["stock_sequence_accepted"] is True and summary["strict_native_sequence_accepted"] is True
                     and str(summary["github_run_id"]) == str(a["run_id"])
                     and str(summary["github_run_attempt"]) == str(a["attempt"])
                     and summary["github_sha"] == a["head_sha"]
                     and summary["runtime"] == provider["receipt_runtime"], "Original complete runtime/group sequence")
                inner_prefix = receipt["member"][:-len("summary.json")]
                if g == 0:
                    stock = summary["stock"]["root"]
                    need(stock["accepted"] is True and stock["verdict"]["ok"] is True
                         and stock["verdict"]["verdict"] == "accepted"
                         and stock["command"]["completed"] is True and stock["command"]["exit_code"] == 0
                         and set(stock["ancestor_modules"]) == set(active["canonical"]),
                         "Original group0 accepted stock canonical cohort")
                    for name, identity in active["canonical"].items():
                        seed = summary["native_canonical_inputs"][name]
                        need(seed["source"] == stock["modules"][name]["source"] == identity
                             and seed["objects"] == stock["modules"][name]["objects"], "Single original stock/native seed")
                for export in provider["exports"]:
                    module = export["module"]
                    section, record_name = export["record_pointer"]
                    need(record_name == module and section == ("native_canonical_inputs"
                         if export["canonical_seed"] else "native"), "Actual original record pointer")
                    record = summary[section][module]
                    source_bytes = inner.read(export["source"]["member"])
                    pin(source_bytes, export["source"], "Original reused source: " + module)
                    need(record["source"] == fields(export["source"]) == fields(graph_rows[module])
                         and re.findall(r"^import ([^\s]+)\s*$", source_bytes.decode(), re.M) == export["imports"]
                         == graph_rows[module]["imports"], "Exact original source/import graph")
                    objects = {n: fields(v) for n, v in export["objects"].items()}
                    need(objects == record["objects"], "Complete original native family record")
                    family(inner, inner_prefix + "native/build/" + module.replace(".", "/"), objects, module)
                    for filename, obj in export["objects"].items():
                        need(inner.fingerprint(obj["member"]) == fields(obj), "Exact native export member")
                    if not export["canonical_seed"]:
                        need(record["complete"] is True
                             and all(record[k]["completed"] is True and record[k]["exit_code"] == 0
                                     for k in ("compiler", "kernel"))
                             and set(record["imports"]) == set(export["imports"]),
                             "Original accepted native compiler/kernel record")
                    value = {"source": export["source"], "objects": objects, "group": g, "fresh_replay": False}
                    if module not in chosen:
                        chosen[module] = value
                        all_sources[module] = {"bytes": source_bytes, "imports": record.get("imports", {})}
                    else:
                        need(fields(chosen[module]["source"]) == fields(export["source"])
                             and chosen[module]["objects"] == objects
                             and all_sources[module]["imports"] == record.get("imports", {}),
                             "All duplicate full families/imports identical")
                inv = inner.complete_inventory(args.text_output / "inventories" / f"group{g}.json.gz")
                retained = inner.retain_text(inner_prefix, args.text_output / f"group{g}", inner=True)
                report["groups"].append({"group": g, "artifact": a, "summary": fp(summary_bytes),
                    "acceptance_report": provider["acceptance_report"], "inventory": inv, "retained_text_files": retained})
            finally:
                if inner is not None:
                    inner.close()
                nested_handle.close()
        need(set(chosen) == expected_reused and len(chosen) == 69, "Exact 69-module reused closure")
        need(result["reused_modules"] == chosen, "Actual selected reused source/object/provider records")
        for module, record in all_sources.items():
            for dep, binding in record["imports"].items():
                need(binding["objects"] == chosen[dep]["objects"], "Exact direct-import full family: " + module)
        expected_artifacts = [dict(p["artifact"], group=p["group"], imports_reused=True) for p in active["groups"]]
        need(result["artifacts"] == expected_artifacts, "Complete eleven actual original inputs")
        expected_cohort = {"group": 0,
            "origin_binding": {"archive_sha256": active["groups"][0]["artifact"]["sha256"],
                               "summary_sha256": active["groups"][0]["receipt"]["sha256"]},
            "acceptance_report": active["groups"][0]["acceptance_report"],
            "canonical_native_import_edges_available": False,
            "basis": "ONE_AUTHENTICATED_ORIGINAL_STOCK_NATIVE_PREFIX_AND_TRUSTED_RUNTIME"}
        need(result["canonical_cohort"] == expected_cohort, "Exact canonical cohort provenance")
        native_prefix = prefix + "native-result/native/build/"
        native_members = set()
        for module, record in chosen.items():
            base = native_prefix + module.replace(".", "/")
            need(outer.read(base + ".lean") == all_sources[module]["bytes"], "Installed reused source exact")
            family(outer, base, record["objects"], module)
            native_members.add(base + ".lean")
            native_members.update(str(PurePosixPath(base).parent / n) for n in record["objects"])
        commands = result["commands"]
        need(len(commands) == 12, "Exactly twelve actual proof commands")
        build = PurePosixPath(commands[0]["cwd"])
        need(build.is_absolute() and build.parts[-3:] == ("native-result", "native", "build"),
             "Actual fresh native build directory")
        bundle = build.parent.parent.parent
        need(bundle.name == "root-group-bundle", "Actual dedicated result bundle")
        runner_temp = bundle.parent
        lean_bin = PurePosixPath(setup["lean_bin"])
        need(lean_bin == runner_temp / "root-standard-runtime/lean-4.33.1-linux/bin", "Actual official runtime path")
        formal = PurePosixPath(setup["commands"][0]["cwd"])
        need(formal.is_absolute() and formal.name == "formal", "Actual pinned formal checkout path")
        need(result["native_search_roots"][0] == str(build)
             and result["native_search_roots"][-1] == str(lean_bin.parent / "lib/lean"),
             "Fresh native prefix first and official standard library last")
        runtime_receipt = active["groups"][0]["receipt_runtime"]
        allowed_roots = {str(formal / ".lake/build/lib/lean"),
                         str(lean_bin.parent / "lib/lean")}
        allowed_roots |= {str(formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean")
                          for p in runtime_receipt["packages"]}
        need(set(result["native_search_roots"][1:-1]) <= allowed_roots, "Only pinned standard package search roots")
        runtime_home = lean_bin.parent.parent
        archive = runtime_home / "lean-4.33.1-linux.tar.zst"
        setup_expected = [
            ("formal-head", ["git", "rev-parse", "HEAD"], formal, 1800, runtime["commit"]),
            ("official-lean-download", ["curl", "--fail", "--silent", "--show-error", "--location",
                "--retry", "3", "--output", str(archive), ARCHIVE_URL], runtime_home, 1200, None),
            ("official-lean-extract", ["tar", "--zstd", "-xf", str(archive)], runtime_home, 1200, None),
            ("lean-version", [str(lean_bin / "lean"), "--version"], formal, 1800, runtime_receipt["version"]),
            ("pinned-mathlib-cache", [str(lean_bin / "lake"), "exe", "cache", "get"], formal, 1800, None)]
        for p in runtime_receipt["packages"]:
            root = formal / ".lake/packages" / p["name"]
            setup_expected += [
                ("package-" + p["name"] + "-head", ["git", "rev-parse", "HEAD"], root, 1800, p["rev"]),
                ("package-" + p["name"] + "-clean", ["git", "diff", "--name-only", "HEAD", "--"], root, 1800, "")]
        setup_expected += [
            ("formal-erdos107-base", [str(lean_bin / "lake"), "build", BASE_TARGET], formal, 1800, None),
            ("formal-clean", ["git", "diff", "--name-only", "HEAD", "--"], formal, 1800, "")]
        need(len(setup["commands"]) == len(setup_expected), "Complete actual bootstrap command inventory")
        for i, (record, spec) in enumerate(zip(setup["commands"], setup_expected)):
            label, argv, cwd, timeout, wanted_stdout = spec
            need(record["label"] == label and record["argv"] == argv and record["cwd"] == str(cwd)
                 and record["executed_argv"] == ["timeout", "--kill-after=30s", str(timeout) + "s", *argv]
                 and record["completed"] is True and record["exit_code"] == 0
                 and math.isfinite(record["seconds"]) and record["seconds"] >= 0,
                 "Actual successful exact bootstrap command: " + label)
            streams = {}
            for kind in ("stdout", "stderr"):
                need(record[kind]["path"] == "_run/runtime-setup/raw/" + label + "." + kind,
                     "Bootstrap raw stream path")
                data = read("runtime-setup/raw/" + label + "." + kind)
                pin(data, record[kind], "Bootstrap raw " + kind)
                need(read(f"native-result/provenance/runtime-setup/{i}.{kind}") == data, "Retained setup stream equality")
                streams[kind] = data
            if wanted_stdout is not None:
                need(streams["stdout"].decode().strip() == wanted_stdout, "Exact runtime revision/version/clean output")
        need(result["runtime_setup"] == {"receipt": fp(setup_bytes), "recipe": setup["recipe"],
             "commands": setup["commands"], "boundary": "TRUSTED_STANDARD_RUNTIME", "github": own_run,
             "independently_authenticated": False, "runtime_object_forest_independently_replayed": False},
             "Gate binds this exact actual bootstrap")
        names, audit_bytes = literal_audit(active)
        pin(audit_bytes, active["audit"], "Six literal public contracts")
        axiom_reports = []
        need(set(result["new_modules"]) == set(new_names), "Exact six new native modules")
        for i, spec in enumerate(new_specs):
            module = spec["module"]
            source = native_prefix + module.replace(".", "/") + ".lean"
            source_bytes = outer.read(source)
            pin(source_bytes, spec, "Exact new source: " + module)
            need(source_bytes == closure_sources[module], "Actual native closure equals independent source checkout")
            need(re.findall(r"^import ([^\s]+)\s*$", source_bytes.decode(), re.M) == graph_rows[module]["imports"],
                 "Exact new source imports")
            if module == active["audit"]["module"]:
                need(source_bytes == audit_bytes, "Actual Audit literal contract source")
            raw_outputs = []
            for offset, phase in enumerate(("compiler", "kernel")):
                record = commands[2 * i + offset]
                label = module + "-" + phase
                argv = ([str(lean_bin / "lean"), *FLAGS, "-o", module.replace(".", "/") + ".olean",
                         module.replace(".", "/") + ".lean"] if phase == "compiler"
                        else [str(lean_bin / "leanchecker"), "-v", module])
                need(record["label"] == label and record["argv"] == argv
                     and record["executed_argv"] == ["timeout", "--kill-after=30s", "1800s", *argv]
                     and record["cwd"] == str(build) and record["exit_code"] == 0
                     and math.isfinite(record["seconds"]) and record["seconds"] >= 0,
                     "Actual exact successful proof command: " + label)
                need(js("native-result/raw/" + label + ".json") == record, "Actual raw command JSON equality")
                stdout, stderr = [read("native-result/raw/" + label + "." + s) for s in ("stdout", "stderr")]
                pin(stdout, record["stdout"], "Actual proof stdout")
                pin(stderr, record["stderr"], "Actual proof stderr")
                need(stderr == b"", "Clean proof command stderr")
                if phase == "kernel":
                    need(stdout.decode().strip() == "replaying " + module, "Actual fresh independent kernel replay")
                raw_outputs.append(stdout)
            messages = [json.loads(line) for line in raw_outputs[0].decode().splitlines() if line.strip()]
            reports = []
            if module != active["audit"]["module"]:
                need(messages == [], "No unexpected closure compiler diagnostics")
            else:
                directives = [(i, line) for i, line in enumerate(audit_bytes.decode().splitlines(), 1)
                              if line.startswith(("#check ", "#print axioms "))]
                need(len(messages) == len(directives) == 12, "Six exact check/axiom message pairs")
                for message, (line_number, directive) in zip(messages, directives):
                    need(message.get("severity") == "information"
                         and PurePosixPath(message.get("fileName", "")).name == module + ".lean"
                         and message.get("pos", {}).get("line") == line_number
                         and message.get("pos", {}).get("column") == 0, "Exact positioned Audit diagnostic")
                    text = str(message.get("data", "")).strip()
                    if directive.startswith("#check "):
                        name = directive.removeprefix("#check ")
                        need(text.startswith(name + " ") or text.startswith(name + "\n"), "Exact checked declaration")
                    else:
                        name = directive.removeprefix("#print axioms ")
                        match = re.fullmatch(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
                        need(match is not None and match.group(1) == name, "Exact named axiom report")
                        axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
                        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
                             "Only standard axioms, no sorry or custom axiom")
                        reports.append({"name": name, "axioms": axioms, "message": message})
                need([x["name"] for x in reports] == names, "Six ordered public axiom reports")
                axiom_reports = reports
            native = result["new_modules"][module]
            need(native["source"] == fp(source_bytes) and native["fresh_candidate_replay"] is True
                 and native["axiom_reports"] == reports, "Actual new-module source/replay/report receipt")
            base = native_prefix + module.replace(".", "/")
            family(outer, base, native["objects"], "new " + module)
            native_members.add(base + ".lean")
            native_members.update(str(PurePosixPath(base).parent / n) for n in native["objects"])
        need({n for n, i in outer.entries.items() if n.startswith(native_prefix) and not i.is_dir()} == native_members,
             "Complete native tree contains only the exact 75 source/native families")
        need(result["exact_type_examples"] == 6 and result["ordered_axiom_reports"] == 6
             and result["fresh_modules"] == 6, "Exact final counts")
        need(js("gate.stdout") == {"complete": True, "status": "NATIVE_REGISTERED_H2_ACCEPTED", "failure": None}
             and read("gate.stderr") == b"", "Actual outer gate exit output")
        bootstrap_stdout = js("bootstrap.stdout")
        need(bootstrap_stdout["complete"] is True and bootstrap_stdout["failure"] is None
             and bootstrap_stdout["report"].endswith("/root-run-evidence/_run/runtime-setup/receipt.json")
             and read("bootstrap.stderr") == b"", "Actual outer setup output")
        index = js("file-index.json")
        indexed = {row["path"]: row for row in index}
        actual = {n[len(prefix):] for n, i in outer.entries.items()
                  if n.startswith(prefix) and not i.is_dir()} - {"file-index.json"}
        need(len(indexed) == len(index) and set(indexed) == actual, "Complete original retained file index")
        for name, row in indexed.items():
            value = outer.fingerprint(prefix + name)
            need(value["bytes"] == row["bytes"] and value["sha256"] == row["sha256"], "Original file index bytes")
        report["outer_inventory"] = outer.complete_inventory(args.text_output / "inventories/root.json.gz")
        report["retained_outer_text_files"] = outer.retain_text(prefix, args.text_output / "outer")
        report.update(complete=True, registered_H2_native_proved=True,
            external_artifact_authenticated=True, safe_full_zip_and_crc_authenticated=True,
            reused_modules=69, freshly_compiled_modules=6, independent_fresh_kernel_replays=6,
            strict_proof_commands=12, exact_literal_contracts=6, public_axiom_reports=axiom_reports,
            successful_bootstrap_commands=len(setup_expected),
            status="AUTHENTICATED_NATIVE_REGISTERED_H2_NO_UPSTREAM_ACCEPTANCE",
            evidence_limit="Authenticates this original recorded run and its complete nested original group archives. No Lean is executed by the reader. Previously accepted imports and the pinned standard runtime are not described as newly replayed.")
        return 0
    except Exception as error:
        report["failure"] = type(error).__name__ + ": " + str(error)
        report["status"] = "REJECTED_OR_INCOMPLETE"
        return 1
    finally:
        if outer is not None:
            outer.close()
        report["checks"] = len(CHECKS)
        report["failed_checks"] = sum(not x["passed"] for x in CHECKS)
        report["elapsed_seconds"] = time.monotonic() - started
        if args.text_output.exists():
            checks_data = (json.dumps(CHECKS, sort_keys=True) + "\n").encode()
            packed = gzip.compress(checks_data, mtime=0)
            (args.text_output / "checks.json.gz").write_bytes(packed)
            report["checks_log"] = fp(packed)
        save(args.report, report)
        print(json.dumps({k: report[k] for k in ("complete", "status", "checks", "failed_checks", "failure")},
                         sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())

