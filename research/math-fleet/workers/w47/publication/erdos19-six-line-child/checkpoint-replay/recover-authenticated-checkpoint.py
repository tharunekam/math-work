"""Recover authenticated E19 compiled dependencies and original W843 checker files."""
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
import urllib.error
import urllib.request
import zipfile

out = Path("results")
formal = Path("formal").resolve()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file, code, message, response_headers, new_url):
        return None

def download(artifact_id, expected_run, expected_head, expected_sha256, expected_bytes):
    endpoint = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/" + str(artifact_id)
    headers = {"Authorization": "Bearer " + os.environ["ARTIFACT_READ_TOKEN"],
               "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    with urllib.request.urlopen(urllib.request.Request(endpoint, headers=headers), timeout=60) as response:
        raw_metadata = response.read()
    metadata = json.loads(raw_metadata)
    assert metadata["workflow_run"]["id"] == expected_run
    assert metadata["workflow_run"]["head_sha"] == expected_head
    assert metadata["digest"] == "sha256:" + expected_sha256
    assert metadata["size_in_bytes"] == expected_bytes and not metadata["expired"]
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(urllib.request.Request(endpoint + "/zip", headers=headers), timeout=60) as response:
            raw_archive = response.read()
    except urllib.error.HTTPError as response:
        if response.code not in (301, 302, 303, 307, 308):
            raise
        with urllib.request.urlopen(response.headers["Location"], timeout=180) as redirected:
            raw_archive = redirected.read()
    assert len(raw_archive) == expected_bytes
    assert hashlib.sha256(raw_archive).hexdigest() == expected_sha256
    folder = out / ("recovered-" + str(expected_run))
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "artifact.json").write_bytes(raw_metadata)
    return folder, zipfile.ZipFile(io.BytesIO(raw_archive))

def archive_file(folder, name, raw):
    relative = PurePosixPath(name)
    assert not relative.is_absolute() and ".." not in relative.parts and "\\" not in name
    destination = folder.joinpath(*relative.parts)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
    identity = {"name": folder.name + "/" + name, "bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(), "chunks": (len(raw) + 4095) // 4096}
    print("RECOVERED_NATIVE_BEGIN " + json.dumps(identity, separators=(",", ":")), flush=True)
    for index, offset in enumerate(range(0, len(raw), 4096)):
        print("RECOVERED_NATIVE_CHUNK " + identity["name"] + " " + str(index) + " " +
              raw[offset:offset + 4096].hex(), flush=True)

folder, bundle = download(16293277044, 48309685143,
    "4308433f3b01e02623a55a1ca232470c7ac17a62",
    "c795cfc957aad3632f33c24720fa9b7d28a3f80cc190b1a620be8c9d1806a9cb", 46055336)
with bundle:
    assert bundle.testzip() is None
    names = bundle.namelist()
    assert len(names) == len(set(names))
    manifest_raw = bundle.read("compiled-checkpoint.json")
    manifest = json.loads(manifest_raw)
    assert manifest["source_commit"] == "9b361c68cd0fe7c5f2ef1087c6a290a57b9c4bff"
    assert manifest["formal_conjectures_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert manifest["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert manifest["lean_archive_sha256"] == "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"
    assert manifest["lean"] == subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip()
    expected_rows = {row["path"]: row for row in manifest["files"]}
    assert len(expected_rows) == len(manifest["files"]) == 4578
    assert hashlib.sha256(json.dumps(manifest["files"], separators=(",", ":")).encode()).hexdigest() == "6426f82e074929ca99c4bf2d813b540d5c37230ba5da4187b1e6358fb00754c5"
    assert all("OMASubmission" not in name for name in expected_rows)
    prebuild = json.loads(bundle.read("prebuild.json"))
    assert prebuild["exit"] == 0 and prebuild["stage_exit"] == 0
    assert prebuild["source_commit"] == manifest["source_commit"]
    assert prebuild["mathlib_commit"] == manifest["mathlib_commit"]
    assert prebuild["formal_conjectures_commit"] == manifest["formal_conjectures_commit"]
    assert len(prebuild["staged_sources"]) == 7
    raw_checkpoint = bundle.read("compiled-checkpoint.tar.gz")
    assert len(raw_checkpoint) == manifest["archive_bytes"] == 46083932
    assert hashlib.sha256(raw_checkpoint).hexdigest() == manifest["archive_sha256"] == "803565fab9a1c1225b266a7992d251eb25789b27156ce1b0b731d6c8ebee2a03"
    (folder / "compiled-checkpoint.json").write_bytes(manifest_raw)
    with tarfile.open(fileobj=io.BytesIO(raw_checkpoint), mode="r:gz") as archive:
        members = archive.getmembers()
        assert len(members) == len(expected_rows)
        assert len({member.name for member in members}) == len(members)
        payloads = {}
        for member in members:
            relative = PurePosixPath(member.name)
            assert member.isfile() and not relative.is_absolute() and ".." not in relative.parts
            assert "\\" not in member.name and member.name in expected_rows
            row = expected_rows[member.name]
            assert member.size == row["bytes"]
            raw = archive.extractfile(member).read()
            assert len(raw) == row["bytes"] and hashlib.sha256(raw).hexdigest() == row["sha256"]
            if not member.name.startswith((".lake/build/", "OMAReductions/", "OMAStatements/")):
                assert member.name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
                payloads[member.name] = raw
            else:
                destination = formal.joinpath(*relative.parts)
                assert destination.is_relative_to(formal)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(raw)
        assert payloads["lake-manifest.json"] == (formal / "lake-manifest.json").read_bytes()
        assert payloads["lean-toolchain"] == (formal / "lean-toolchain").read_bytes()
        configuration = (formal / "lakefile.toml").read_text(encoding="utf-8")
        for library in ("OMAReductions", "OMAStatements"):
            options = "leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
            globs = 'globs = ["' + library + '.+"]'
            if 'name = "' + library + '"' not in configuration:
                configuration += '\n[[lean_lib]]\nname = "' + library + '"\n' + globs + "\n" + options + "\n"
            elif globs + "\n" + options not in configuration:
                configuration = configuration.replace(globs + "\n", globs + "\n" + options + "\n", 1)
        assert configuration.encode() == payloads["lakefile.toml"]
        (formal / "lakefile.toml").write_bytes(payloads["lakefile.toml"])
    for row in prebuild["staged_sources"]:
        raw = (Path("canonical") / row["path"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == row["sha256"]
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["git_blob"]
        staged = formal.joinpath(*row["module"].split(".")).with_suffix(".lean")
        assert staged.read_bytes() == raw
    restored = {"utc": datetime.now(timezone.utc).isoformat(), "original_run": 48309685143,
                "original_source": manifest["source_commit"], "repaired_source": "3eceed9aca63f28543f2f4ca8886a977c1f4a6e3",
                "dependency_prebuild_exit": prebuild["exit"], "authenticated_files": len(expected_rows),
                "compiled_archive_sha256": manifest["archive_sha256"], "exact_prerequisites": prebuild["staged_sources"],
                "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(), "restored": True}
    (out / "restored-dependencies.json").write_text(json.dumps(restored, indent=2) + "\n", encoding="utf-8")
    print("E19_RESTORED " + json.dumps(restored, separators=(",", ":")), flush=True)
    for name in names:
        if "/" not in name and name.endswith((".log", ".exit", ".verdict.json", "diagnostics.txt", ".sha")):
            archive_file(folder, name, bundle.read(name))
        elif name in ("prebuild.json", "registered-targets.json", "prerequisites.json", "lean-version.txt", "windows-checker-environment.json"):
            archive_file(folder, name, bundle.read(name))

try:
    folder, bundle = download(16292332898, 48253602805,
        "10c6cf0c2e20630b849c622d1c4db784bd3d90aa",
        "fbbba3edd0bf1484a013100d25041c805817546d8289406a13368dd787bdfa21", 881641)
    with bundle:
        assert bundle.testzip() is None
        inventory = []
        for name in bundle.namelist():
            if name.endswith("/"):
                continue
            raw = bundle.read(name)
            inventory.append({"path": name, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()})
            if "/" not in name and name.endswith((".log", ".exit", ".verdict.json", ".json", ".txt", ".sha")):
                archive_file(folder, name, raw)
            elif name.startswith(("official-before/", "official-after/")) and name.endswith(".json"):
                archive_file(folder, name, raw)
        archive_file(folder, "inventory.json", (json.dumps(inventory, indent=2) + "\n").encode())
except Exception as error:
    failure = {"scope": "W843 raw stock archive", "utc": datetime.now(timezone.utc).isoformat(), "error": repr(error)}
    (out / "w843-recovery-failure.json").write_text(json.dumps(failure, indent=2) + "\n", encoding="utf-8")
    print("W843_RECOVERY_FAILURE " + json.dumps(failure, separators=(",", ":")), flush=True)
