"""Package authenticated outer ZIP receipt members without changing their bytes."""
from __future__ import annotations

import gzip
import hashlib
import io
import json
import platform
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import zipfile
import zlib

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "durable-receipt-packet"
ORIGINAL = ROOT / "geometry-original-16725013656.zip"
EXPECTED = "a5f085af8076b22a92d10f584fe90c826bde050eefca21d311c29f19782b73e5"
OMITTED_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")
CANONICAL = "verification/erdos128/session-3kmy/geometry/receipts/49227921378/"


def binding(raw: bytes) -> dict:
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def write_json(name: str, value: object) -> None:
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def check(raw: bytes, expected: dict) -> None:
    actual = binding(raw)
    assert all(actual[key] == expected[key] for key in actual), (actual, expected)


def produce_archive(destination, included: dict) -> None:
    with zipfile.ZipFile(ORIGINAL) as source:
        with gzip.GzipFile(filename="", mode="wb", fileobj=destination, mtime=0, compresslevel=9) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as target:
                for name, expected in sorted(included.items()):
                    raw = source.read(name)
                    check(raw, expected)
                    info = tarfile.TarInfo(name)
                    info.size = len(raw)
                    info.mtime = 0
                    info.mode = 0o644
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    target.addfile(info, io.BytesIO(raw))


def main() -> None:
    OUT.mkdir(exist_ok=True)
    original_binding = binding(ORIGINAL.read_bytes())
    assert original_binding["bytes"] == 33153987 and original_binding["sha256"] == EXPECTED
    members = json.loads((ROOT / "original-receipts-member-bindings.json").read_bytes())
    objects = json.loads((ROOT / "accepted-object-bindings.json").read_bytes())
    with zipfile.ZipFile(ORIGINAL) as source:
        infos = source.infolist()
        assert len(infos) == len(members) == 537
        assert {info.filename for info in infos} == set(members)
        for info in infos:
            path = PurePosixPath(info.filename)
            assert not info.is_dir() and not path.is_absolute() and ".." not in path.parts
            assert info.file_size == members[info.filename]["bytes"]
    included = {name: value for name, value in members.items() if not name.endswith(OMITTED_SUFFIXES)}
    omitted = {name: value for name, value in members.items() if name.endswith(OMITTED_SUFFIXES)}
    assert len(included) == 483 and len(omitted) == len(objects) == 54
    assert sum(row["bytes"] for row in omitted.values()) == 126700784
    for row in objects:
        candidates = [record for name, record in omitted.items() if name.endswith("/" + row["module"].replace(".", "/") + ".olean")]
        assert len(candidates) == 1, row["module"]
        assert all(candidates[0][key] == row[key] for key in ("bytes", "sha256", "git_blob"))
    archive_path = OUT / "receipt-nonobjects.tar.gz"
    with archive_path.open("wb") as destination:
        produce_archive(destination, included)
    archive_binding = binding(archive_path.read_bytes())
    # A second independent emission verifies deterministic tar/gzip bytes without another disk copy.
    replay = io.BytesIO()
    produce_archive(replay, included)
    assert binding(replay.getvalue()) == archive_binding
    with tarfile.open(archive_path, "r:gz") as archive:
        infos = archive.getmembers()
        assert [info.name for info in infos] == sorted(included)
        for info in infos:
            assert info.isfile() and info.mode == 0o644 and info.uid == info.gid == info.mtime == 0
            check(archive.extractfile(info).read(), included[info.name])
    assert binding(ORIGINAL.read_bytes()) == original_binding
    for name in ("local-authentication.json", "accepted-object-bindings.json", "original-receipts-member-bindings.json", "diagnostic-receipts-member-bindings.json"):
        shutil.copyfile(ROOT / name, OUT / name)
    (OUT / "original").mkdir(exist_ok=True)
    selected = ("verdict.json", "commands.json", "request.json", "runtime.json", "SHA256SUMS", "0170-compile-RouterFinal.stdout", "0170-compile-RouterFinal.stderr")
    for name in selected:
        source = ROOT / "original-receipts" / "e128-3kmy-verification" / name
        check(source.read_bytes(), members["e128-3kmy-verification/" + name])
        shutil.copyfile(source, OUT / "original" / name)
    (OUT / "diagnostic").mkdir(exist_ok=True)
    shutil.copyfile(ROOT / "diagnostic-receipts" / "geometry-diagnostic" / "authentication.json", OUT / "diagnostic" / "authentication.json")
    shutil.copyfile(Path(__file__), OUT / "package_geometry_receipts.py")
    write_json("receipt-archive-manifest.json", {
        "schema_version": 1,
        "session_id": "sess-20261214-0602-3kmy",
        "kind": "DERIVED_DETERMINISTIC_ORIGINAL_RECEIPT_ARCHIVE",
        "archive": {"path": "receipt-nonobjects.tar.gz", **archive_binding},
        "original_artifact": {
            "repository": "tharunekam/math-work", "run_id": 49227921378, "artifact_id": 16725013656,
            "source_commit": "0c60aed8c2af84d7fc57dd369a97d57c4986980d",
            "event_head": "96e46b41aeaffc7668214f7e2a1b10ce19bd4ca6",
            "local_filename": ORIGINAL.name, **original_binding,
            "member_count": 537, "uncompressed_bytes": 131503615,
            "complete_original_zip_unchanged": True,
        },
        "format": {"outer_format": "gzip-compressed POSIX PAX tar", "member_order": "lexicographic path", "member_mode": "0644", "mtime": 0, "uid": 0, "gid": 0, "uname": "", "gname": "", "gzip_filename": "", "gzip_mtime": 0, "gzip_compresslevel": 9, "python": platform.python_version(), "zlib": zlib.ZLIB_VERSION},
        "deterministic_second_emission_matches": True,
        "included_member_count": len(included),
        "included_original_bytes": sum(row["bytes"] for row in included.values()),
        "included_members": included,
        "excluded_member_count": len(omitted),
        "excluded_original_bytes": sum(row["bytes"] for row in omitted.values()),
        "excluded_members": omitted,
        "exclusion_rule": {"scope": "original outer ZIP regular members only", "path_suffixes": list(OMITTED_SUFFIXES)},
        "nested_original_archives": {name: row for name, row in included.items() if name.endswith((".zip", ".tar.gz"))},
        "nested_archive_policy": "Both original imported-common ZIP members are retained byte-for-byte as provenance, without recursive rewriting. These opaque prior artifacts may contain historical common objects; they do not replace the 54 excluded top-level accepted object bindings.",
        "inherited_object_status": "54 original accepted objects: 8 unchanged historical common imports with fresh kernel passes and 46 newly compiled objects with strict compile and fresh kernel passes. All 54 exact outer object binaries remain in the complete original ZIP and are omitted from this derived receipt archive.",
        "proof_status": "Original run failed at RouterFinal command 170. Receipt preservation performs no new Lean execution and establishes no full geometry, donor, or registered theorem acceptance.",
        "passed_stage_counts": {"fresh_kernel_imported": 8, "strict_compile": 46, "fresh_kernel": 46},
        "original_command_count": 171,
        "derived_archive_is_original_artifact": False,
        "canonical_directory": CANONICAL,
    })
    inventory = []
    for path in sorted(OUT.rglob("*")):
        if path.is_file() and path.name != "packet-inventory.json":
            inventory.append({"path": CANONICAL + path.relative_to(OUT).as_posix(), "local_path": str(path), **binding(path.read_bytes())})
    write_json("packet-inventory.json", inventory)
    print(json.dumps({"archive": archive_binding, "included_members": len(included), "omitted_objects": len(omitted), "packet_files": len(inventory), "inventory": str(OUT / "packet-inventory.json")}))


if __name__ == "__main__":
    main()
