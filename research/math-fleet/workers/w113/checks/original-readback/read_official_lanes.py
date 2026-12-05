"""Read original early C00 ZIPs and verify the source, allocation, and per-file official decision."""

import hashlib
import io
import json
from pathlib import Path
import time
from urllib.request import Request, urlopen
import zipfile

RUN = 47509014649
HEAD = "c583fdfb56f1210d0b360c76c173c65d35955585"
PACKAGE = "2a498abedd9dc4e25575c0cb13d101e6fc421782"
ARCHIVE = "c3ce79927af536523886d6ed0eace3e31520380dd862f4d3092e13363231e617"
CHECKER = "25c248ed94754e6a5aefc04211cdee17c6ff7b8c"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def load_bytes(artifact, cache):
    cache.mkdir(parents=True, exist_ok=True)
    dest = cache / (str(artifact["id"]) + ".zip")
    if not dest.exists():
        url = (
            f'https://nightly.link/tharunekam/math-work/actions/artifacts/{int(artifact["id"])}.zip'
        )
        request = Request(url, headers={"User-Agent": "W113-authenticated-original-proof-reader"})
        for attempt in range(3):
            try:
                with urlopen(request, timeout=35) as response:
                    data = response.read()
            except OSError:
                if attempt == 2:
                    raise
                time.sleep(2 + 2 * attempt)
                continue
            if (
                len(data) == artifact["size_in_bytes"]
                and "sha256:" + hashlib.sha256(data).hexdigest() == artifact["digest"]
            ):
                dest.write_bytes(data)
                break
            if attempt == 2:
                raise ValueError(f'Unverified original ZIP {artifact["id"]}')
            time.sleep(2)
    data = dest.read_bytes()
    assert (
        len(data) == artifact["size_in_bytes"]
        and "sha256:" + hashlib.sha256(data).hexdigest() == artifact["digest"]
    )
    return data


def verify(artifact, lane, targets, data):
    assert artifact["name"] == f"w113-early-c00-lane-{lane}-{HEAD}"
    official_run = artifact["workflow_run"]
    assert (
        official_run["id"] == RUN
        and official_run["head_sha"] == HEAD
        and official_run["head_branch"] == "research/math-fleet/w113"
    )
    assert official_run["repository_id"] == official_run["head_repository_id"] == 1481102258
    checked = []
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        assert z.testzip() is None and len(z.namelist()) == len(set(z.namelist()))
        get = lambda name: z.read(name).decode().strip()
        allocation = json.loads(get("allocation.json"))
        assert allocation == {
            "region": 0,
            "lane": lane,
            "lane_count": 98,
            "all_nonoverlapping_targets": 392,
            "archive_sha256": ARCHIVE,
            "package_commit": PACKAGE,
        }
        order = get("targets.txt").splitlines()
        assert order == [x["file"] for x in targets] and len(order) == 4
        hashes = json.loads(get("manifest.json"))
        assert hashes == {x["file"]: x["sha256"] for x in targets}
        versions = get("versions.txt").splitlines()
        assert versions[:2] == [CHECKER, FORMAL] and "version 4.33.1" in versions[2]
        tools = {
            "tools/check.sh": "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf",
            "tools/lint.py": "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f",
        }
        assert all(
            [digest, path] in [v.split() for v in versions[3:]] for path, digest in tools.items()
        )
        for row in targets:
            path = row["file"]
            prefix = Path(path).stem + "/"
            if prefix + "verdict.json" not in z.namelist():
                checked.append({"source": path, "sha256": row["sha256"], "decision": "no-verdict"})
                continue
            verdict = json.loads(get(prefix + "verdict.json"))
            lint = json.loads(get(prefix + "lint.json"))
            command = get(prefix + "command.txt").split()
            exit_code = int(get(prefix + "exit-code.txt"))
            assert get(prefix + "source.sha256") == row["sha256"] + "  " + path
            assert command == [
                "bash",
                "tools/check.sh",
                path,
                f"/home/runner/work/math-work/math-work/results/lane{lane}/{Path(path).stem}/verdict.json",
            ]
            assert lint["file"] == verdict["file"] == path
            if verdict.get("verdict") == "accepted":
                assert lint["ok"] and not lint["errors"] and exit_code == 0
                assert (
                    verdict["reason"]
                    == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
                )
            checked.append(
                {
                    "source": path,
                    "sha256": row["sha256"],
                    "bytes": row["bytes"],
                    "decision": verdict["verdict"],
                    "reason": verdict.get("reason"),
                    "kind": verdict.get("type"),
                    "exit": exit_code,
                    "command": command,
                    "lint_sha256": hashlib.sha256(z.read(prefix + "lint.json")).hexdigest(),
                    "verdict_sha256": hashlib.sha256(z.read(prefix + "verdict.json")).hexdigest(),
                }
            )
    return {
        "lane": lane,
        "run": RUN,
        "head": HEAD,
        "artifact_id": artifact["id"],
        "zip_sha256": artifact["digest"],
        "zip_bytes": len(data),
        "targets": checked,
    }
