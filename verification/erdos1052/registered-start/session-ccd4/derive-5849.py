"""Derive the 5849 source packet with only the two reviewed adapter repairs.

The frozen packet and the candidate checkout are read-only. This program
does not compile Lean, run the archived runner, or claim proof acceptance.
"""
import argparse
import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import zlib

PACKET = "verification/erdos1052/witeg-forest/registered-5849"
ARCHIVE = "registered-5849-sources.tar.gz"
INPUTS = "registered-5849-inputs.json"
RUNNER = "replay_registered_5849.py"
SPECIAL = "WitegRegistered5849.lean"
ARCHIVE_SHA256 = "3a2f1c006f554dc66fffb638fe902f201848378d78636ac9add113ba9a595787"
ORIGINAL_BLOBS = {
    ARCHIVE: "3d19162e1ccd713753729f12ba90a30f72542f50",
    INPUTS: "dbde748e58c3558cb2cc0c0bc171fb98e3d96f1e",
    RUNNER: "81ad36a8e9843561e5bcba0abf254922535894f5",
    SPECIAL: "b665c18e19687fc3e77ee8ca7c79efeaa2e1dfb5",
}
REPAIRS = {
    "WitegRegisteredStart": {
        "old_blob": "6c74a2324317a3a0925fb97803a44c77cf05acbd",
        "old_sha256": "f371fa4ed8feea9b429555ae350a7f569f2f0531cb239898925fe47974feed9c",
        "new_blob": "123937f6bc75b35100103a456c3fb77d023f870d",
        "new_sha256": "69d44d73acd4e6150b82c290d9ecee01e9d2b9d7ea52f2b02baa7551743ee145",
        "declaration": "theorem initial_state",
    },
    "WitegRegisteredBalance": {
        "old_blob": "3b19ca22821ba21086cb87b5f1376f318d95c300",
        "old_sha256": "2cc240dabeb9efcdeaa2bd7d01efc7280cad301724e3c87819409d6107790f46",
        "new_blob": "c6ac6554e2e0fe73520998f54e6bd7bde7a14ed9",
        "new_sha256": "e894fd69d432fc74c3b739994c500b886e8de931af0a74088363f74464c1ac7f",
        "declaration": "theorem from_registered",
    },
}
PINS = {
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "upstream_commit": "688c48fe95ba7b37479061ef2a411c9549fb66c4",
    "parent_blob": "462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(
        ["git", "-C", str(repo), *args], text=True
    ).strip()


def tracked(candidate, relative, expected_blob=None):
    data = (candidate / relative).read_bytes()
    blob = git_blob(data)
    require(git(candidate, "rev-parse", "HEAD:" + relative) == blob,
            "worktree bytes differ from candidate commit: " + relative)
    if expected_blob is not None:
        require(blob == expected_blob, "unexpected Git blob: " + relative)
    return data


def statement(data, declaration):
    marker = declaration.encode("ascii")
    require(data.count(marker) == 1, "ambiguous declaration: " + declaration)
    remainder = data.split(marker, 1)[1]
    require(b" := by" in remainder, "missing proof boundary: " + declaration)
    return marker + remainder.split(b" := by", 1)[0]


def read_archive(data, meta):
    require(digest(data) == meta["archive_sha256"], "archive SHA-256 mismatch")
    names = list(meta["modules"])
    require(len(names) == 305, "expected exactly 305 modules")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", n) for n in names),
            "invalid module name")
    sources = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        members = archive.getmembers()
        require(len(members) == 305, "unexpected archive member count")
        require([m.name for m in members] == [n + ".lean" for n in names],
                "archive order, membership, or duplicate mismatch")
        for name, member in zip(names, members):
            require(member.isfile(), "non-regular source member: " + member.name)
            handle = archive.extractfile(member)
            require(handle is not None, "unreadable source member: " + member.name)
            source = handle.read()
            require(len(source) == member.size, "truncated source: " + member.name)
            require(digest(source) == meta["modules"][name],
                    "source hash mismatch: " + name)
            sources[name] = source
    return sources


def pack_sources(names, sources):
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=buffer, mode="wb",
                       compresslevel=9, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w",
                          format=tarfile.USTAR_FORMAT) as archive:
            for name in names:
                data = sources[name]
                member = tarfile.TarInfo(name + ".lean")
                member.size = len(data)
                member.mode = 0o644
                member.uid = member.gid = member.mtime = 0
                member.uname = member.gname = ""
                archive.addfile(member, io.BytesIO(data))
    return buffer.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--expected-commit", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    candidate = args.candidate.resolve()
    output = args.out.resolve()
    require(re.fullmatch(r"[0-9a-f]{40}", args.expected_commit) is not None,
            "expected-commit must be a full Git SHA")
    require(git(candidate, "rev-parse", "HEAD") == args.expected_commit,
            "candidate differs from expected commit")
    require(not output.exists(), "output must be a new directory")
    require(output != candidate and candidate not in output.parents,
            "output must be outside the candidate checkout")

    frozen = {
        name: tracked(candidate, PACKET + "/" + name, blob)
        for name, blob in ORIGINAL_BLOBS.items()
    }
    original_meta = json.loads(frozen[INPUTS])
    require(original_meta["archive_sha256"] == ARCHIVE_SHA256,
            "unexpected frozen archive binding")
    for key, value in PINS.items():
        require(original_meta[key] == value, "unexpected pin: " + key)
    original_sources = read_archive(frozen[ARCHIVE], original_meta)
    require(original_sources["WitegRegistered5849"] == frozen[SPECIAL],
            "standalone specialization differs from archived specialization")
    names = list(original_meta["modules"])
    derived_sources = dict(original_sources)
    repairs = {}
    for name, spec in REPAIRS.items():
        before = original_sources[name]
        after = tracked(candidate, "lemmas/" + name + ".lean", spec["new_blob"])
        require(git_blob(before) == spec["old_blob"], "wrong old Git blob: " + name)
        require(digest(before) == spec["old_sha256"], "wrong old SHA-256: " + name)
        require(digest(after) == spec["new_sha256"], "wrong new SHA-256: " + name)
        require(statement(before, spec["declaration"]) ==
                statement(after, spec["declaration"]),
                "theorem signature changed: " + name)
        require(before != after, "expected a changed adapter: " + name)
        derived_sources[name] = after
        repairs[name] = {
            **spec, "before_bytes": len(before), "after_bytes": len(after),
            "exact_signature_preserved": True,
        }
    changed = {n for n in names if original_sources[n] != derived_sources[n]}
    require(changed == set(REPAIRS), "unexpected changed module set")
    require(len(names) - len(changed) == 303, "expected 303 identical modules")

    derived_archive = pack_sources(names, derived_sources)
    derived_meta = copy.deepcopy(original_meta)
    derived_meta["archive_sha256"] = digest(derived_archive)
    derived_meta["modules"] = {n: digest(derived_sources[n]) for n in names}
    for key in original_meta:
        if key not in {"modules", "archive_sha256"}:
            require(derived_meta[key] == original_meta[key],
                    "unapproved metadata change: " + key)
    require(read_archive(derived_archive, derived_meta) == derived_sources,
            "derived archive failed round-trip validation")
    derived_inputs = (json.dumps(derived_meta, indent=2) + "\n").encode("utf-8")
    module_bindings = [{
        "name": n, "changed": n in changed,
        "original_sha256": original_meta["modules"][n],
        "derived_sha256": derived_meta["modules"][n],
    } for n in names]
    report = {
        "kind": "source-derivation",
        "session": "sess-20261210-0109-ccd4",
        "candidate_commit": args.expected_commit,
        "proof_verification_performed": False,
        "source_derivation_verified": True,
        "module_count": 305, "unchanged_module_count": 303,
        "changed_modules": sorted(changed),
        "original_archive_sha256": digest(frozen[ARCHIVE]),
        "original_inputs_sha256": digest(frozen[INPUTS]),
        "original_git_blobs": ORIGINAL_BLOBS,
        "derived_archive_sha256": digest(derived_archive),
        "derived_archive_git_blob": git_blob(derived_archive),
        "derived_inputs_sha256": digest(derived_inputs),
        "derived_inputs_git_blob": git_blob(derived_inputs),
        "runner_unchanged": True,
        "specialization_unchanged": True,
        "pins_and_external_imports_preserved": True,
        "repairs": repairs, "modules": module_bindings,
        "python": sys.version, "zlib": zlib.ZLIB_RUNTIME_VERSION,
    }

    # All reads and source validations finish before any output is created.
    output.mkdir(parents=True, exist_ok=False)
    (output / ARCHIVE).write_bytes(derived_archive)
    (output / INPUTS).write_bytes(derived_inputs)
    (output / RUNNER).write_bytes(frozen[RUNNER])
    (output / SPECIAL).write_bytes(frozen[SPECIAL])
    baseline = output / "frozen-input"
    baseline.mkdir()
    for name, data in frozen.items():
        (baseline / name).write_bytes(data)
    for kind, source_map in [("original", original_sources),
                             ("repaired", derived_sources)]:
        folder = output / "adapter-sources" / kind
        folder.mkdir(parents=True)
        for name in REPAIRS:
            (folder / (name + ".lean")).write_bytes(source_map[name])
    builder = Path(__file__).resolve().read_bytes()
    (output / "derive-5849.py").write_bytes(builder)
    report["builder_sha256"] = digest(builder)
    report["builder_git_blob"] = git_blob(builder)
    report_path = output / "source-bindings-ccd4.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("CCD4_DERIVED_PACKET " + json.dumps({
        "candidate_commit": args.expected_commit,
        "packet": str(output), "modules": 305, "unchanged": 303,
        "changed": sorted(changed),
        "archive_sha256": digest(derived_archive),
        "bindings_sha256": digest(report_path.read_bytes()),
        "proof_verification_performed": False,
    }), flush=True)


if __name__ == "__main__":
    main()
