"""Authenticate retry2 and preserve a compact byte-exact delta receipt packet."""
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "compact-receipt-packet"
ORIGINAL = ROOT / "components-repair2-16729823805.zip"
BASE = ROOT.parent / "49239729256"
PREFIX = "e128-3kmy-fin10-components-probe/"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")
CANONICAL = "verification/erdos128/session-3kmy/components/receipts/49242072750/"
EVENT = "f67ed84cf00ae12f3209ea613afd7e6d5642694d"
SOURCE = "48af01b41d61e5e6b964624e83710dfc6cfad9c1"


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def require(actual, expected):
    assert all(actual[key] == expected[key] for key in ("bytes", "sha256", "git_blob"))


def write_json(name, obj):
    (OUT / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def main():
    OUT.mkdir(exist_ok=True)
    archive_binding = binding(ORIGINAL.read_bytes())
    assert archive_binding["bytes"] == 65393790
    assert archive_binding["sha256"] == "ec5ff7229d8abc78402133ef5d1bd2b9cb9a8f1c4863c20cf39486dbefea2035"
    baseline = json.loads((BASE / "member-bindings.json").read_bytes())
    members, omitted, unchanged, changed = {}, {}, {}, {}
    with zipfile.ZipFile(ORIGINAL) as z:
        infos = z.infolist()
        assert len(infos) == len({info.filename for info in infos}) == 557
        for info in infos:
            path = PurePosixPath(info.filename)
            assert not path.is_absolute() and ".." not in path.parts and not info.is_dir()
            assert ((info.external_attr >> 16) & 0o170000) in (0, 0o100000)
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            total = 0
            with z.open(info) as source:
                while chunk := source.read(1048576):
                    total += len(chunk)
                    sha.update(chunk)
                    git.update(chunk)
            assert total == info.file_size
            row = {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest(),
                   "zip_crc32": f"{info.CRC:08x}"}
            members[info.filename] = row
            if info.filename.endswith(SUFFIXES):
                omitted[info.filename] = row
                assert row == baseline[info.filename]
            elif row == baseline.get(info.filename):
                unchanged[info.filename] = row
            else:
                assert info.file_size < 1_000_000, "Unexpected large changed non-object member"
                changed[info.filename] = z.read(info)
        assert len(omitted) == 55
        for prefix in (PREFIX, "e128-3kmy-components-probe-environment/"):
            for line in z.read(prefix + "SHA256SUMS").decode().splitlines():
                sha, sep, name = line.partition("  ")
                assert sep and members[prefix + name]["sha256"] == sha
        verdict = json.loads(z.read(PREFIX + "verdict.json"))
        commands = json.loads(z.read(PREFIX + "commands.json"))
        assert verdict["github_sha"] == EVENT and verdict["github_run"] == "49242072750"
        assert verdict["source_commit"] == SOURCE and verdict["source_tree"] == "f7aa3a9609e65268934f2da72fb32532d51c0e20"
        assert verdict["status"] == "failed_targeted_probe" and len(commands) == 88
        assert [(s["kind"], s["module"], s["exit"]) for s in verdict["stages"]] == [
            ("strict_compile", "MeshFifteen", 0), ("fresh_kernel", "MeshFifteen", 0)]
        assert len(verdict["sources"]) == 65 and verdict["inherited"]["module_count"] == 54
        for row in verdict["sources"]:
            require(members[PREFIX + "objects/" + row["module"] + ".lean"], row)
        for row in verdict["objects"]:
            require(members[PREFIX + "objects/" + row["module"] + ".olean"], row)
        for row in verdict["inherited"]["copied_objects"]:
            require(members[PREFIX + "objects/" + row["path"]], row)
        helper = "verification/erdos128/session-3kmy/diagnostics/probe_fin10_components.py"
        expected_helper = subprocess.check_output(["git", "show", EVENT + ":" + helper], cwd=ROOT.parents[1] / "math-work")
        require(binding(expected_helper), verdict["probe_source"])
        require(members["control/" + helper], verdict["probe_source"])
        for row in commands:
            for channel in ("stdout", "stderr"):
                require(members[PREFIX + row[channel]["path"]], row[channel])
        failed = [r for r in commands if r["exit_code"] != 0 or r.get("timed_out") or r.get("launch_error")]
        assert len(failed) == 1 and failed[0]["label"] == "compile-CoversUnion"
        row = failed[0]
        stdout = z.read(PREFIX + row["stdout"]["path"])
        stderr = z.read(PREFIX + row["stderr"]["path"])
        assert stdout == b"CoversUnion.lean:45:79: error: unexpected token 'omit'; expected 'lemma'\n" and stderr == b""
        selected = ["verdict.json", "commands.json", "runtime.json", "SHA256SUMS", "extra-source-bindings.json",
                    "0085-compile-MeshFifteen.stdout", "0085-compile-MeshFifteen.stderr",
                    "0086-kernel-MeshFifteen.stdout", "0086-kernel-MeshFifteen.stderr",
                    "0087-compile-CoversUnion.stdout", "0087-compile-CoversUnion.stderr"]
        for name in selected:
            (OUT / name).write_bytes(z.read(PREFIX + name))
        (OUT / "CoversUnion-failed-source.lean").write_bytes(z.read(PREFIX + "objects/CoversUnion.lean"))

    def emit(destination):
        with gzip.GzipFile(filename="", mode="wb", fileobj=destination, mtime=0, compresslevel=9) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as target:
                for name, raw in sorted(changed.items()):
                    info = tarfile.TarInfo(name)
                    info.size = len(raw)
                    info.mode = 0o644
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    target.addfile(info, io.BytesIO(raw))

    delta = OUT / "changed-direct-receipts.tar.gz"
    with delta.open("wb") as destination:
        emit(destination)
    check = io.BytesIO()
    emit(check)
    assert binding(check.getvalue()) == binding(delta.read_bytes())
    with tarfile.open(delta, "r:gz") as source:
        assert [item.name for item in source.getmembers()] == sorted(changed)
        for item in source.getmembers():
            assert source.extractfile(item).read() == changed[item.name]
    assert binding(ORIGINAL.read_bytes()) == archive_binding
    prior = {"repository": "tharunekam/math-work", "commit": "9d4017ec5ee960f0b3fd70f43a2e3fbf7baed89c",
             "directory": "verification/erdos128/session-3kmy/components/receipts/49239729256/",
             "archive_git_blob": "7a62128bbad7d9eb0d001728122b37af550be683",
             "archive_sha256": "d77dc30bbaaaefe66f40a7da34a6aabd87349a0b1cc001cb4aff915d9d4ce3e4",
             "complete_member_bindings_git_blob": "e03827afefd2da5388894d2c0611ac0f49a7188d"}
    write_json("complete-artifact-member-bindings.json", members)
    write_json("source-bindings.json", verdict["sources"])
    write_json("receipt-delta-manifest.json", {"schema_version": 1, "session_id": "sess-20261214-0602-3kmy",
        "kind": "COMPACT_RETRY2_EXACT_RECEIPT_DELTA", "original_artifact": {"id": 16729823805,
        "run_id": 49242072750, "event_head": EVENT, "source_commit": SOURCE, **archive_binding},
        "delta_archive": {"path": delta.name, **binding(delta.read_bytes())},
        "original_zip_unchanged_locally": True, "prior_evidence": prior,
        "changed_members_preserved": {name: members[name] for name in changed},
        "unchanged_members_exactly_equal_to_prior": unchanged, "omitted_object_bindings": omitted,
        "counts": {"complete_outer_members": 557, "changed_nonobject_members": len(changed),
                   "unchanged_nonobject_members": len(unchanged), "omitted_objects": len(omitted)},
        "interpretation": "Every current member is accounted for: changed non-object bytes in this delta archive, byte-identical non-object bytes in the referenced durable prior packet (whose nested archives were expanded), or explicitly bound compiled objects retained only in the complete original ZIP. No compiled objects were extracted.",
        "deterministic_second_emission_matches": True, "new_local_lean_execution": False})
    write_json("local-authentication.json", {"schema_version": 1, "session_id": "sess-20261214-0602-3kmy",
        "status": "COMPLETE_ORIGINAL_ARTIFACT_AND_DIRECT_RECEIPTS_AUTHENTICATED", "artifact_id": 16729823805,
        "run_id": 49242072750, "event_commit": EVENT, "source_commit": SOURCE,
        "archive": {"local_filename": ORIGINAL.name, **archive_binding},
        "all_557_members_streamed_crc_and_hash_verified": True, "both_direct_digest_indexes_verified": True,
        "all_88_command_stream_bindings_verified": True, "all_65_source_bindings_verified": True,
        "all_55_objects_match_prior_byte_bindings": True, "probe_source": verdict["probe_source"],
        "fresh_successful_stages": verdict["stages"], "fresh_successful_objects": verdict["objects"],
        "failed_command": row, "failed_stdout": binding(stdout), "failed_stderr": binding(stderr),
        "source_repair_proposal": "Move the existing boundary omit command above its documentation comment; no proof/typeclass-list/gate changes.",
        "scope": "MeshFifteen passed strict compilation and an independent kernel again. CoversUnion failed on parsing the annotation placement. Nine targets remained unattempted. No full or registered acceptance.",
        "new_local_lean_execution": False, "prior_evidence": prior})
    shutil.copyfile(Path(__file__), OUT / "package_retry2_receipts.py")
    inventory = [{"path": CANONICAL + path.name, "local_path": str(path), **binding(path.read_bytes())}
                 for path in sorted(OUT.iterdir()) if path.is_file() and path.name != "packet-inventory.json"]
    write_json("packet-inventory.json", inventory)
    print(json.dumps({"delta_archive": binding(delta.read_bytes()), "changed_members": len(changed),
        "unchanged_members": len(unchanged), "omitted_objects": len(omitted), "files": len(inventory),
        "inventory": str(OUT / "packet-inventory.json")}))


if __name__ == "__main__":
    main()
