"""Preserve exact original W402 checker archives and their byte digests."""
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile

ARCHIVES = (
    (15961248447, "cfe0838655382e69b20b5ae17ee343612c83f71f9fc0b656b1a38a5f1bb5641a"),
    (15961020404, "b86876932c3b6806fe0244c10af85db722d43b77778beb98f85651ae783c8773"),
    (15959654742, "7bd0ec0354e4237702a07075ced5c1d59a09bc2e8391e52e1172f36693d6eb78"),
)


def main(receipts):
    receipts.mkdir(parents=True, exist_ok=True)
    for artifact, expected in ARCHIVES:
        target = receipts / ("original-" + str(artifact) + ".zip")
        observation = {"artifact": artifact, "expected_sha256": expected}
        try:
            with target.open("wb") as output:
                subprocess.run(
                    ["gh", "api", "repos/tharunekam/math-work/actions/artifacts/" +
                     str(artifact) + "/zip"],
                    stdout=output, stderr=subprocess.PIPE, check=True, timeout=120)
            raw = target.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            if digest != expected:
                raise ValueError("original archive digest mismatch")
            observation["sha256"] = digest
            observation["bytes"] = len(raw)
            print("W402_ARCHIVE_B64=" + str(artifact) + "," + digest + "," +
                  base64.b64encode(raw).decode("ascii"), flush=True)
            with zipfile.ZipFile(target) as archive:
                observation["members"] = []
                for name in archive.namelist():
                    if name.endswith("/"):
                        continue
                    member = archive.read(name)
                    observation["members"].append({
                        "path": name,
                        "sha256": hashlib.sha256(member).hexdigest(),
                        "bytes": len(member),
                    })
                for name in archive.namelist():
                    if name.endswith("-verdict.json"):
                        member = archive.read(name)
                        print("W402_ORIGINAL_VERDICT_B64=" + json.dumps({
                            "artifact": artifact,
                            "path": name,
                            "sha256": hashlib.sha256(member).hexdigest(),
                            "base64": base64.b64encode(member).decode("ascii"),
                        }, sort_keys=True), flush=True)
        except Exception as error:
            observation["error"] = str(error)
        (receipts / ("original-" + str(artifact) + ".json")).write_text(
            json.dumps(observation, indent=2, sort_keys=True) + "\n",
            encoding="utf-8")
        print("W402_ARCHIVE_OBSERVATION " + json.dumps(observation, sort_keys=True),
              flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
