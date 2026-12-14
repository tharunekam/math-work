"""Deterministic receipt-only archive, expanding object-bearing archive provenance."""
from __future__ import annotations
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import platform
import shutil
import tarfile
import zipfile
import zlib

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT / "components-original-16729187093.zip"
OUT = ROOT / "durable-receipt-packet"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")
CANONICAL = "verification/erdos128/session-3kmy/components/receipts/49239729256/"


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def main():
    OUT.mkdir(exist_ok=True)
    original_binding = binding(ORIGINAL.read_bytes())
    assert original_binding["bytes"] == 65393619
    assert original_binding["sha256"] == "78e3d6dfe9e7077d31d9754340a71038f9e633ba72930bf167ffc35316bad15e"
    original_index = json.loads((ROOT / "member-bindings.json").read_bytes())
    complete = {}
    payloads = {}
    included = []
    omitted_objects = []
    carriers = []

    def scan_tar(raw, archive_id, prefix, depth):
        assert depth <= 4
        complete[archive_id] = {}
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:*") as source:
            infos = source.getmembers()
            assert len(infos) == len({info.name for info in infos})
            for info in sorted(infos, key=lambda item: item.name):
                path = PurePosixPath(info.name)
                assert not path.is_absolute() and ".." not in path.parts
                if info.isdir():
                    continue
                assert info.isfile() and info.size <= 400_000_000
                data = source.extractfile(info).read()
                assert len(data) == info.size
                record = binding(data)
                complete[archive_id][info.name] = record
                if info.name.endswith(SUFFIXES):
                    omitted_objects.append({"archive_id": archive_id, "member": info.name, **record})
                else:
                    assert not info.name.endswith((".zip", ".tar.gz"))
                    tar_path = prefix + path.as_posix()
                    assert tar_path not in payloads
                    payloads[tar_path] = data
                    included.append({"tar_path": tar_path, "archive_id": archive_id,
                                     "member": info.name})

    def scan(source, archive_id, prefix, depth):
        assert depth <= 4
        infos = source.infolist()
        assert len(infos) == len({info.filename for info in infos})
        complete[archive_id] = {}
        for info in sorted(infos, key=lambda item: item.filename):
            path = PurePosixPath(info.filename)
            assert not path.is_absolute() and ".." not in path.parts
            assert ((info.external_attr >> 16) & 0o170000) in (0, 0o040000, 0o100000)
            if info.is_dir():
                continue
            assert info.file_size <= 400_000_000
            if info.filename.endswith(SUFFIXES):
                sha = hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                total = 0
                with source.open(info) as handle:
                    while chunk := handle.read(1048576):
                        total += len(chunk)
                        sha.update(chunk)
                        git.update(chunk)
                assert total == info.file_size
                record = {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                omitted_objects.append({"archive_id": archive_id, "member": info.filename, **record})
            else:
                raw = source.read(info)
                assert len(raw) == info.file_size
                record = binding(raw)
                if info.filename.endswith((".zip", ".tar.gz")):
                    child_id = "embedded-" + str(len(carriers) + 1).zfill(4)
                    carriers.append({"archive_id": archive_id, "member": info.filename,
                                     "expanded_as": child_id,
                                     "format": "zip" if info.filename.endswith(".zip") else "tar.gz",
                                     **record})
                    if info.filename.endswith(".zip"):
                        with zipfile.ZipFile(io.BytesIO(raw)) as child:
                            scan(child, child_id, "embedded/" + child_id + "/", depth + 1)
                    else:
                        scan_tar(raw, child_id, "embedded/" + child_id + "/", depth + 1)
                else:
                    tar_path = prefix + info.filename
                    assert tar_path not in payloads
                    payloads[tar_path] = raw
                    included.append({"tar_path": tar_path, "archive_id": archive_id,
                                     "member": info.filename})
            record["zip_crc32"] = f"{info.CRC:08x}"
            complete[archive_id][info.filename] = record
            if archive_id == "outer":
                assert record == original_index[info.filename]

    with zipfile.ZipFile(ORIGINAL) as source:
        scan(source, "outer", "", 0)
    assert complete["outer"] == original_index
    assert len([item for item in omitted_objects if item["archive_id"] == "outer"]) == 55
    assert len([item for item in carriers if item["archive_id"] == "outer"]) == 1
    assert carriers[0]["sha256"] == "a5f085af8076b22a92d10f584fe90c826bde050eefca21d311c29f19782b73e5"
    assert sum(map(len, complete.values())) == len(included) + len(omitted_objects) + len(carriers)

    def emit(destination):
        with gzip.GzipFile(filename="", mode="wb", fileobj=destination, mtime=0, compresslevel=9) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as target:
                for name, raw in sorted(payloads.items()):
                    info = tarfile.TarInfo(name)
                    info.size = len(raw)
                    info.mode = 0o644
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    target.addfile(info, io.BytesIO(raw))

    archive = OUT / "receipt-nonobjects.tar.gz"
    with archive.open("wb") as destination:
        emit(destination)
    archive_binding = binding(archive.read_bytes())
    second = io.BytesIO()
    emit(second)
    assert binding(second.getvalue()) == archive_binding
    with tarfile.open(archive, "r:gz") as check:
        members = check.getmembers()
        assert [info.name for info in members] == sorted(payloads)
        for info in members:
            assert info.isfile() and info.mode == 0o644 and info.mtime == info.uid == info.gid == 0
            assert check.extractfile(info).read() == payloads[info.name]
    assert binding(ORIGINAL.read_bytes()) == original_binding

    write_json(OUT / "complete-member-bindings.json", complete)
    write_json(OUT / "receipt-archive-manifest.json", {
        "schema_version": 1, "session_id": "sess-20261214-0602-3kmy",
        "kind": "DERIVED_RECURSIVE_NONOBJECT_RECEIPT_ARCHIVE",
        "original_artifact": {"repository": "tharunekam/math-work", "artifact_id": 16729187093,
            "run_id": 49239729256, "event_head": "3243db8f90ce7b4a311f5160d347bc6508faf4d3",
            "local_filename": ORIGINAL.name, **original_binding},
        "derived_archive": {"path": archive.name, **archive_binding},
        "complete_original_zip_unchanged_locally": True,
        "format": {"archive": "gzip-compressed POSIX PAX tar", "order": "lexicographic tar path",
            "mtime": 0, "uid": 0, "gid": 0, "uname": "", "gname": "", "mode": "0644",
            "gzip_filename": "", "gzip_mtime": 0, "gzip_compresslevel": 9,
            "python": platform.python_version(), "zlib": zlib.ZLIB_VERSION},
        "deterministic_second_emission_matches": True,
        "included_member_count": len(included),
        "included_original_bytes": sum(map(len, payloads.values())),
        "included_members": sorted(included, key=lambda item: item["tar_path"]),
        "complete_binding_manifest": "complete-member-bindings.json",
        "omitted_object_member_count": len(omitted_objects),
        "omitted_objects": omitted_objects,
        "object_exclusion_suffixes": list(SUFFIXES),
        "expanded_archive_carrier_count": len(carriers),
        "expanded_archive_carriers": carriers,
        "carrier_policy": "Original embedded ZIP and tar.gz carrier bytes are omitted from the derived tar, with exact bindings recorded here. Every contained non-object member is preserved byte-for-byte under its embedded archive namespace. Every contained compiled-object occurrence is explicitly bound and omitted. No objects were extracted to disk.",
        "count_interpretation": "Object occurrence counts include repeated historical copies inside nested artifacts; they do not denote distinct new proofs. This run accepted 54 inherited objects and one new MeshFifteen object before CoversUnion failed.",
        "proof_status": "One fresh MeshFifteen strict compile/kernel pair passed. CoversUnion failed on unused section instances. Nine targets were unattempted. Packaging executes no Lean and grants no full donor or registered acceptance.",
        "canonical_directory": CANONICAL,
    })
    for name in ("local-authentication.json", "repair-static-review.json", "CoversUnion-omit-repair.diff"):
        shutil.copyfile(ROOT / name, OUT / name)
    for name in ("verdict.json", "commands.json", "runtime.json", "SHA256SUMS", "extra-source-bindings.json",
                 "0085-compile-MeshFifteen.stdout", "0085-compile-MeshFifteen.stderr",
                 "0086-kernel-MeshFifteen.stdout", "0086-kernel-MeshFifteen.stderr",
                 "0087-compile-CoversUnion.stdout", "0087-compile-CoversUnion.stderr"):
        shutil.copyfile(ROOT / "authenticated-receipts" / name, OUT / name)
    shutil.copyfile(Path(__file__), OUT / "package_component_receipts.py")
    inventory = [{"path": CANONICAL + path.name, "local_path": str(path), **binding(path.read_bytes())}
                 for path in sorted(OUT.iterdir()) if path.is_file() and path.name != "packet-inventory.json"]
    write_json(OUT / "packet-inventory.json", inventory)
    print(json.dumps({"archive": archive_binding, "included_members": len(included),
        "omitted_object_occurrences": len(omitted_objects), "expanded_archive_carriers": len(carriers),
        "complete_binding_counts": {key: len(value) for key, value in complete.items()},
        "packet_files": len(inventory), "inventory": str(OUT / "packet-inventory.json")}))


if __name__ == "__main__":
    main()
