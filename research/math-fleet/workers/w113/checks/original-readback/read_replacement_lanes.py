"""Authenticate each original C04/C08 checker receipt and its exact physical source bytes."""

import base64
import io
import json
import os
import subprocess
import tarfile
import zipfile
from hashlib import sha256
from pathlib import Path

from read_official_lanes import (
    ARCHIVE as C00_ARCHIVE,
    CHECKER,
    FORMAL,
    PACKAGE as C00_PACKAGE,
    load_bytes,
)

RUN = 47503528689
HEAD = "d39c5dd8e373489e6b38a818a2fb452cfc035fb7"
SOURCE = "research/math-fleet/workers/w113/release/physical/"
PIN = {
    0: C00_ARCHIVE,
    4: "2ffbec3d3192a4b7c1323cdc5d4c6197a75ce71f4c6fce2fe5a61e80573d0518",
    8: "1894a62592c1fae1bdffe942f0e14b2d95438fec248aa54724e63a968a505818",
}
TOOLS = {
    "tools/check.sh": "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf",
    "tools/lint.py": "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f",
}
HASH = lambda b: sha256(b).hexdigest()


def registered_payload(region, repo):
    mirror = os.environ.get("W113_REGISTERED_C00_SOURCES") if region == 0 else None
    if mirror:
        root = Path(mirror)
        manifest_bytes = (root / "manifest.json").read_bytes()
        header = ("blob " + str(len(manifest_bytes))).encode() + bytes([0])
        from hashlib import sha1
        assert sha1(header + manifest_bytes).hexdigest() == "809dbc36b71cb0d5c79cbced47b8e37a9ffd522f"
        manifest = json.loads(manifest_bytes)
        assert manifest["region"] == 0 and manifest["sha256"] == PIN[0]
        raw = (root / "sources.tar.xz").read_bytes()
        assert HASH(raw) == PIN[0]
        offset = 0
        for k, part in enumerate(manifest["parts"]):
            assert part["path"] == f"sources-{k:02}.xz.b64" and part["bytes"] > 0
            end = offset + part["bytes"]
            assert end <= len(raw) and HASH(raw[offset:end]) == part["sha256"]
            offset = end
        assert offset == len(raw)
        return manifest, raw
    revision = C00_PACKAGE if region == 0 else HEAD
    directory = SOURCE + f"C{region:02d}"
    packed = subprocess.check_output(
        ["git", "-C", str(repo), "archive", revision, "--", directory], timeout=300
    )
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:") as bundle:
        records = {item.name: bundle.extractfile(item).read() for item in bundle if item.isfile()}
    del packed

    def get(name):
        return records[directory + "/" + name]

    m = json.loads(get("manifest.json"))
    assert m["region"] == region and m["sha256"] == PIN[region]
    chunks = []
    for ix, part in enumerate(m["parts"]):
        assert part["path"] == f"sources-{ix:02}.xz.b64"
        b = base64.b64decode(get(part["path"]).strip(), validate=True)
        assert len(b) == part["bytes"] and HASH(b) == part["sha256"]
        chunks.append(b)
    raw = b"".join(chunks)
    assert HASH(raw) == PIN[region]
    return m, raw


def source_inputs(region, repo):
    m, raw = registered_payload(region, repo)
    sources = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r|xz") as t:
        for f in t:
            assert f.isfile() and f.name not in sources and 0 < f.size <= 524288
            b = t.extractfile(f).read()
            assert HASH(b) == m["files"][f.name]
            sources[f.name] = {"source_sha256": HASH(b), "source_bytes": len(b)}
    assert list(sources) == m["paths"]
    assert (
        len(m["physical_cases"]) == {0: 392, 4: 82, 8: 154}[region]
        and len(sources) == len(m["physical_cases"]) + 2
    )
    lanes = {0: 98, 4: 8, 8: 12}[region]
    loads = [0] * lanes
    layout = [[] for _ in loads]
    for r in sorted(m["physical_cases"], key=lambda x: (-x["source_bytes"], x["file"])):
        path = r["file"]
        assert sources[path]["source_bytes"] == r["source_bytes"]
        k = min(
            (i for i in range(lanes) if region != 0 or len(layout[i]) < 4),
            key=lambda i: (loads[i], i),
        )
        layout[k].append(path)
        loads[k] += r["source_bytes"] + 20000
    for group in layout:
        group.sort(key=lambda x: (x.count("."), x))
    return sources, layout


def verify(artifact, region, lane, sources, layout, cache):
    raw = load_bytes(artifact, cache)
    run = artifact["workflow_run"]
    assert (
        run["id"] == RUN
        and run["head_sha"] == HEAD
        and run["head_branch"] == "research/math-fleet/w113"
        and run["repository_id"] == run["head_repository_id"] == 1481102258
    )
    proved = []
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None and len(z.namelist()) == len(set(z.namelist()))
        get = lambda n: z.read(n).decode().strip()
        ts = get("targets.txt").splitlines()
        assert ts == layout[lane]
        assert json.loads(get("allocation.json")) == {
            "region": region,
            "lane": lane,
            "lanes": len(layout),
            "archive_sha256": PIN[region],
            "verified_target_count": sum(map(len, layout)),
        }
        assert json.loads(get("manifest.json")) == {t: sources[t]["source_sha256"] for t in ts}
        vs = get("versions.txt").splitlines()
        assert (
            vs[:2] == [CHECKER, FORMAL]
            and "version 4.33.1" in vs[2]
            and all(h + "  " + n in vs for n, h in TOOLS.items())
        )
        for t in ts:
            stem = Path(t).stem
            pre = stem + "/"
            digest = sources[t]["source_sha256"]
            if pre + "verdict.json" not in z.namelist():
                proved.append(dict(path=t, decision="no-verdict", **sources[t]))
                continue
            assert get(pre + "source.sha256") == digest + "  " + t
            command = get(pre + "command.txt")
            assert command.split() == [
                "bash",
                "tools/check.sh",
                t,
                "/home/runner/work/math-work/math-work/results/" + stem + "/verdict.json",
            ]
            v = json.loads(get(pre + "verdict.json"))
            l = json.loads(get(pre + "lint.json"))
            rc = int(get(pre + "exit-code.txt"))
            assert v["file"] == l["file"] == t
            if v["verdict"] == "accepted":
                assert (
                    rc == 0
                    and l["ok"]
                    and not l["errors"]
                    and v["reason"]
                    == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
                )
            proved.append(
                dict(
                    path=t,
                    command=command,
                    decision=v["verdict"],
                    exit=rc,
                    reason=v["reason"],
                    kind=v.get("type"),
                    lint_sha256=HASH(z.read(pre + "lint.json")),
                    verdict_sha256=HASH(z.read(pre + "verdict.json")),
                    **sources[t],
                )
            )
    return dict(
        region=region,
        lane=lane,
        artifact_id=artifact["id"],
        zip_sha256=artifact["digest"],
        zip_bytes=artifact["size_in_bytes"],
        name=artifact["name"],
        decisions=proved,
    )
